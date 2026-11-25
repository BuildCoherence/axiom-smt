use std::collections::{HashMap, HashSet};
use std::sync::Arc;

use crate::check_control::{CheckControl, ProducerFailure, StopReason};
use crate::encoding::{ClauseId, Literal, TheoryAtom, Variable};
use crate::encoding_check::CheckedEncoding;
pub(crate) use crate::model::{ClassId, GroundValue};
use crate::query::QuerySnapshot;
use crate::session::AssertionId;
use crate::term::{Declaration, Operator, Sort, Term};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum CandidateError {
    InvalidSupport(Term),
    MissingVariable(Variable),
    UnexpectedVariable(Variable),
    MissingClass(Term),
    UnexpectedClass(Term),
    WrongClassSort {
        term: Term,
        expected: Sort,
        actual: Sort,
    },
    FalseSelector(AssertionId),
    FalseAssumption(usize),
    FalseClause(ClauseId),
    BooleanTermDisagreement(Term),
    EqualityDisagreement(TheoryAtom),
    IteBranchDisagreement(Term),
    CongruenceDisagreement {
        declaration: Declaration,
        left: Term,
        right: Term,
    },
}

pub(crate) struct SmtCandidate {
    checked: Arc<CheckedEncoding>,
    assignment: HashMap<Variable, bool>,
    values: HashMap<Term, GroundValue>,
}

impl SmtCandidate {
    pub(crate) fn from_partition(
        checked: Arc<CheckedEncoding>,
        assignment: HashMap<Variable, bool>,
        classes: HashMap<Term, ClassId>,
    ) -> Result<Self, CandidateError> {
        match Self::from_partition_inner(checked, assignment, classes, None) {
            Ok(candidate) => Ok(candidate),
            Err(ProducerFailure::Invalid(error)) => Err(error),
            Err(ProducerFailure::Stopped(_)) => unreachable!("unbounded candidate construction"),
        }
    }

    pub(crate) fn from_partition_controlled(
        checked: Arc<CheckedEncoding>,
        assignment: HashMap<Variable, bool>,
        classes: HashMap<Term, ClassId>,
        control: &CheckControl,
    ) -> Result<Self, ProducerFailure<CandidateError>> {
        Self::from_partition_inner(checked, assignment, classes, Some(control))
    }

    fn from_partition_inner(
        checked: Arc<CheckedEncoding>,
        assignment: HashMap<Variable, bool>,
        classes: HashMap<Term, ClassId>,
        control: Option<&CheckControl>,
    ) -> Result<Self, ProducerFailure<CandidateError>> {
        let encoding = checked.encoding();
        let snapshot = encoding.snapshot();
        let terms = reachable_terms(snapshot, control)?;
        let mut required = HashSet::new();
        for clause in encoding.clauses() {
            poll(control)?;
            for literal in &clause.literals {
                poll(control)?;
                required.insert(literal.variable);
            }
        }
        for assertion in encoding.assertions() {
            poll(control)?;
            required.insert(assertion.selector.variable);
        }
        for assumption in encoding.assumptions() {
            poll(control)?;
            required.insert(assumption.literal.variable);
        }
        for &atom in encoding.theory_atoms() {
            poll(control)?;
            required.insert(Variable::Theory(atom));
        }
        for &term in &terms {
            poll(control)?;
            if let Some(literal) = encoding.term_literal(term) {
                required.insert(literal.variable);
            }
        }
        for &variable in &required {
            poll(control)?;
            if !assignment.contains_key(&variable) {
                return Err(CandidateError::MissingVariable(variable).into());
            }
        }
        for &variable in assignment.keys() {
            poll(control)?;
            if !required.contains(&variable) {
                return Err(CandidateError::UnexpectedVariable(variable).into());
            }
        }

        let mut values = HashMap::with_capacity(terms.len());
        for &term in &terms {
            poll(control)?;
            let node = snapshot
                .term(term)
                .ok_or(CandidateError::InvalidSupport(term))?;
            if is_boolean(snapshot, term)? {
                if classes.contains_key(&term) {
                    return Err(CandidateError::UnexpectedClass(term).into());
                }
                let literal = encoding
                    .term_literal(term)
                    .ok_or(CandidateError::InvalidSupport(term))?;
                values.insert(term, GroundValue::Bool(literal_value(literal, &assignment)));
            } else {
                let class = classes
                    .get(&term)
                    .copied()
                    .ok_or(CandidateError::MissingClass(term))?;
                if class.sort != node.sort {
                    return Err(CandidateError::WrongClassSort {
                        term,
                        expected: node.sort,
                        actual: class.sort,
                    }
                    .into());
                }
                values.insert(term, GroundValue::Uninterpreted(class));
            }
        }
        for &term in classes.keys() {
            poll(control)?;
            if !values.contains_key(&term) {
                return Err(CandidateError::UnexpectedClass(term).into());
            }
        }

        for assertion in encoding.assertions() {
            poll(control)?;
            if !literal_value(assertion.selector, &assignment) {
                return Err(CandidateError::FalseSelector(assertion.id).into());
            }
        }
        for (ordinal, assumption) in encoding.assumptions().iter().enumerate() {
            poll(control)?;
            if !literal_value(assumption.literal, &assignment) {
                return Err(CandidateError::FalseAssumption(ordinal).into());
            }
        }

        let mut applications: HashMap<(Declaration, Vec<GroundValue>), (Term, GroundValue)> =
            HashMap::new();
        for &term in &terms {
            poll(control)?;
            let node = snapshot
                .term(term)
                .ok_or(CandidateError::InvalidSupport(term))?;
            if let Operator::Apply(declaration) = node.operator {
                let actual = values[&term];
                let mut arguments = Vec::with_capacity(node.arguments.len());
                for child in &node.arguments {
                    poll(control)?;
                    arguments.push(values[child]);
                }
                let key = (declaration, arguments);
                if let Some(&(left, expected)) = applications.get(&key) {
                    if actual != expected {
                        return Err(CandidateError::CongruenceDisagreement {
                            declaration,
                            left,
                            right: term,
                        }
                        .into());
                    }
                } else {
                    applications.insert(key, (term, actual));
                }
            }
        }
        for &term in &terms {
            poll(control)?;
            let node = snapshot
                .term(term)
                .ok_or(CandidateError::InvalidSupport(term))?;
            if node.operator == Operator::Ite && !is_boolean(snapshot, term)? {
                let branch = if values[&node.arguments[0]] == GroundValue::Bool(true) {
                    node.arguments[1]
                } else {
                    node.arguments[2]
                };
                if values[&term] != values[&branch] {
                    return Err(CandidateError::IteBranchDisagreement(term).into());
                }
            }
        }
        for &atom in encoding.theory_atoms() {
            poll(control)?;
            if let TheoryAtom::Equality(left, right) = atom {
                let actual = assignment[&Variable::Theory(atom)];
                if actual != (values[&left] == values[&right]) {
                    return Err(CandidateError::EqualityDisagreement(atom).into());
                }
            }
        }

        for &term in &terms {
            poll(control)?;
            let node = snapshot
                .term(term)
                .ok_or(CandidateError::InvalidSupport(term))?;
            if is_boolean(snapshot, term)? {
                let expected = evaluate_boolean(node.operator, &node.arguments, &values, control)
                    .map_err(ProducerFailure::Stopped)?;
                if let Some(expected) = expected {
                    if values[&term] != GroundValue::Bool(expected) {
                        return Err(CandidateError::BooleanTermDisagreement(term).into());
                    }
                }
            }
        }

        for clause in encoding.clauses() {
            poll(control)?;
            let mut satisfied = false;
            for &literal in &clause.literals {
                poll(control)?;
                satisfied |= literal_value(literal, &assignment);
            }
            if !satisfied {
                return Err(CandidateError::FalseClause(clause.id).into());
            }
        }

        poll(control)?;

        Ok(Self {
            checked,
            assignment,
            values,
        })
    }

    pub(crate) fn checked(&self) -> &CheckedEncoding {
        &self.checked
    }

    pub(crate) fn assignment(&self) -> &HashMap<Variable, bool> {
        &self.assignment
    }

    pub(crate) fn value(&self, term: Term) -> Option<GroundValue> {
        self.values.get(&term).copied()
    }

    pub(crate) fn values(&self) -> impl Iterator<Item = (Term, GroundValue)> + '_ {
        self.values.iter().map(|(&term, &value)| (term, value))
    }
}

fn reachable_terms(
    snapshot: &QuerySnapshot,
    control: Option<&CheckControl>,
) -> Result<Vec<Term>, ProducerFailure<CandidateError>> {
    let mut seen = HashSet::new();
    let mut order = Vec::new();
    let mut pending = Vec::new();
    for assertion in snapshot.assertions() {
        poll(control)?;
        pending.push((assertion.term, false));
    }
    for assumption in snapshot.assumptions() {
        poll(control)?;
        pending.push((assumption.term, false));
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
        let node = snapshot
            .term(term)
            .ok_or(CandidateError::InvalidSupport(term))?;
        pending.push((term, true));
        for &child in node.arguments.iter().rev() {
            poll(control)?;
            pending.push((child, false));
        }
    }
    Ok(order)
}

fn is_boolean(snapshot: &QuerySnapshot, term: Term) -> Result<bool, CandidateError> {
    let node = snapshot
        .term(term)
        .ok_or(CandidateError::InvalidSupport(term))?;
    Ok(snapshot
        .sort(node.sort)
        .ok_or(CandidateError::InvalidSupport(term))?
        .name
        .is_none())
}

fn literal_value(literal: Literal, assignment: &HashMap<Variable, bool>) -> bool {
    assignment[&literal.variable] != literal.negated
}

fn evaluate_boolean(
    operator: Operator,
    arguments: &[Term],
    values: &HashMap<Term, GroundValue>,
    control: Option<&CheckControl>,
) -> Result<Option<bool>, StopReason> {
    let value = |term| values[&term] == GroundValue::Bool(true);
    Ok(Some(match operator {
        Operator::BitVector(_) => return Ok(None),
        Operator::BoolConst(value) => value,
        Operator::Apply(_) => return Ok(None),
        Operator::Equal => values[&arguments[0]] == values[&arguments[1]],
        Operator::Distinct => {
            let mut seen = HashSet::new();
            let mut distinct = true;
            for term in arguments {
                poll_raw(control)?;
                if !seen.insert(values[term]) {
                    distinct = false;
                    break;
                }
            }
            distinct
        }
        Operator::Not => !value(arguments[0]),
        Operator::And => {
            let mut all = true;
            for &term in arguments {
                poll_raw(control)?;
                if !value(term) {
                    all = false;
                    break;
                }
            }
            all
        }
        Operator::Or => {
            let mut any = false;
            for &term in arguments {
                poll_raw(control)?;
                if value(term) {
                    any = true;
                    break;
                }
            }
            any
        }
        Operator::Implies => !value(arguments[0]) || value(arguments[1]),
        Operator::Xor => value(arguments[0]) ^ value(arguments[1]),
        Operator::Ite => value(if value(arguments[0]) {
            arguments[1]
        } else {
            arguments[2]
        }),
    }))
}

fn poll_raw(control: Option<&CheckControl>) -> Result<(), StopReason> {
    control.map_or(Ok(()), CheckControl::poll)
}

fn poll<E>(control: Option<&CheckControl>) -> Result<(), ProducerFailure<E>> {
    poll_raw(control).map_err(ProducerFailure::Stopped)
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::cell::Cell;
    use std::rc::Rc;
    use std::time::Duration;

    use crate::check_control::{ProducerFailure, StopReason};
    use crate::encoding::Encoding;
    use crate::encoding_check::check;
    use crate::query::CheckLimits;
    use crate::session::Session;

    #[derive(Clone, Copy)]
    struct Names {
        sort: Sort,
        other_sort: Sort,
        a: Term,
        b: Term,
        fa: Term,
        fb: Term,
        pa: Term,
        pb: Term,
        h_true: Term,
        h_pa: Term,
        q_pa: Term,
        nested: Term,
        inner: Term,
        c: Term,
        eq_ab: Term,
        distinct_ab: Term,
        f: Declaration,
        p: Declaration,
        h: Declaration,
        q: Declaration,
        a_decl: Declaration,
        b_decl: Declaration,
        c_decl: Declaration,
        z_decl: Declaration,
    }

    struct Fixture {
        checked: Arc<CheckedEncoding>,
        names: Names,
    }

    fn fixture() -> Fixture {
        fixture_with_assumption(false)
    }

    fn fixture_with_assumption(negative_c: bool) -> Fixture {
        let mut session = Session::new();
        let sort = session.declare_sort("U").unwrap();
        let other_sort = session.declare_sort("V").unwrap();
        let bool_sort = session.bool_sort();
        let a_decl = session.declare("a", &[], sort).unwrap();
        let b_decl = session.declare("b", &[], sort).unwrap();
        let c_decl = session.declare("c", &[], bool_sort).unwrap();
        let z_decl = session.declare("z", &[], other_sort).unwrap();
        let f = session.declare("f", &[sort], sort).unwrap();
        let p = session.declare("p", &[sort], bool_sort).unwrap();
        let h = session.declare("h", &[bool_sort], sort).unwrap();
        let q = session.declare("q", &[bool_sort], bool_sort).unwrap();
        let a = session.apply(a_decl, &[]).unwrap();
        let b = session.apply(b_decl, &[]).unwrap();
        let c = session.apply(c_decl, &[]).unwrap();
        let z = session.apply(z_decl, &[]).unwrap();
        let truth = session.bool_const(true).unwrap();
        let fa = session.apply(f, &[a]).unwrap();
        let fb = session.apply(f, &[b]).unwrap();
        let pa = session.apply(p, &[a]).unwrap();
        let pb = session.apply(p, &[b]).unwrap();
        let h_true = session.apply(h, &[truth]).unwrap();
        let h_pa = session.apply(h, &[pa]).unwrap();
        let q_true = session.apply(q, &[truth]).unwrap();
        let q_pa = session.apply(q, &[pa]).unwrap();
        let eq_ab = session.construct(Operator::Equal, &[a, b]).unwrap();
        let eq_p = session.construct(Operator::Equal, &[pa, pb]).unwrap();
        let eq_h = session.construct(Operator::Equal, &[h_true, h_pa]).unwrap();
        let eq_q = session.construct(Operator::Equal, &[q_true, q_pa]).unwrap();
        let eq_z = session.construct(Operator::Equal, &[z, z]).unwrap();
        let distinct_ab = session.construct(Operator::Distinct, &[a, b]).unwrap();
        let not_distinct = session.construct(Operator::Not, &[distinct_ab]).unwrap();
        let inner = session.construct(Operator::Ite, &[c, fa, h_true]).unwrap();
        let nested = session
            .construct(Operator::Ite, &[pa, inner, h_pa])
            .unwrap();
        let p_nested = session.apply(p, &[nested]).unwrap();
        let p_fb = session.apply(p, &[fb]).unwrap();
        let bool_distinct = session.construct(Operator::Distinct, &[pa, pb]).unwrap();
        let not_bool_distinct = session.construct(Operator::Not, &[bool_distinct]).unwrap();
        for term in [
            eq_ab,
            eq_p,
            eq_h,
            eq_q,
            eq_z,
            not_distinct,
            not_bool_distinct,
            pa,
            p_nested,
            p_fb,
        ] {
            session.assert(term, None).unwrap();
        }
        let assumption = if negative_c {
            session.construct(Operator::Not, &[c]).unwrap()
        } else {
            c
        };
        let snapshot = session
            .prepare_query(&[assumption, assumption], CheckLimits::default())
            .unwrap();
        let encoding = Encoding::from_snapshot(snapshot.clone()).unwrap();
        let checked = Arc::new(check(encoding, &snapshot).unwrap());
        Fixture {
            checked,
            names: Names {
                sort,
                other_sort,
                a,
                b,
                fa,
                fb,
                pa,
                pb,
                h_true,
                h_pa,
                q_pa,
                nested,
                inner,
                c,
                eq_ab,
                distinct_ab,
                f,
                p,
                h,
                q,
                a_decl,
                b_decl,
                c_decl,
                z_decl,
            },
        }
    }

    struct OracleTable {
        rows: HashMap<(Declaration, Vec<GroundValue>), GroundValue>,
    }

    fn table(names: Names, size: u32, bits: usize) -> OracleTable {
        let u = |ordinal| {
            GroundValue::Uninterpreted(ClassId {
                sort: names.sort,
                ordinal,
            })
        };
        let v = GroundValue::Uninterpreted(ClassId {
            sort: names.other_sort,
            ordinal: 90,
        });
        let bit = |index| bits & (1usize << index) != 0;
        let mut rows = HashMap::new();
        rows.insert((names.a_decl, vec![]), u(10 + u32::from(bit(0)) % size));
        rows.insert((names.b_decl, vec![]), u(10 + u32::from(bit(1)) % size));
        rows.insert((names.c_decl, vec![]), GroundValue::Bool(bit(10)));
        rows.insert((names.z_decl, vec![]), v);
        for index in 0..size {
            rows.insert(
                (names.f, vec![u(10 + index)]),
                u(10 + u32::from(bit(2 + index as usize)) % size),
            );
            rows.insert(
                (names.p, vec![u(10 + index)]),
                GroundValue::Bool(bit(4 + index as usize)),
            );
        }
        for flag in [false, true] {
            let index = usize::from(flag);
            rows.insert(
                (names.h, vec![GroundValue::Bool(flag)]),
                u(10 + u32::from(bit(6 + index)) % size),
            );
            rows.insert(
                (names.q, vec![GroundValue::Bool(flag)]),
                GroundValue::Bool(bit(8 + index)),
            );
        }
        OracleTable { rows }
    }

    fn oracle_value(
        snapshot: &QuerySnapshot,
        table: &OracleTable,
        cache: &mut HashMap<Term, GroundValue>,
        term: Term,
    ) -> GroundValue {
        if let Some(&value) = cache.get(&term) {
            return value;
        }
        let node = snapshot.term(term).unwrap();
        let arguments: Vec<_> = node
            .arguments
            .iter()
            .map(|&child| oracle_value(snapshot, table, cache, child))
            .collect();
        let as_bool = |index: usize| match arguments[index] {
            GroundValue::Bool(value) => value,
            GroundValue::Uninterpreted(_) => panic!("Boolean argument"),
        };
        let value = match node.operator {
            Operator::BitVector(_) => unreachable!("QF_UF fixture"),
            Operator::BoolConst(value) => GroundValue::Bool(value),
            Operator::Apply(declaration) => table.rows[&(declaration, arguments.clone())],
            Operator::Equal => GroundValue::Bool(arguments[0] == arguments[1]),
            Operator::Distinct => GroundValue::Bool(
                arguments
                    .iter()
                    .enumerate()
                    .all(|(index, value)| !arguments[..index].contains(value)),
            ),
            Operator::Not => GroundValue::Bool(!as_bool(0)),
            Operator::And => GroundValue::Bool((0..arguments.len()).all(as_bool)),
            Operator::Or => GroundValue::Bool((0..arguments.len()).any(as_bool)),
            Operator::Implies => GroundValue::Bool(!as_bool(0) || as_bool(1)),
            Operator::Xor => GroundValue::Bool(as_bool(0) ^ as_bool(1)),
            Operator::Ite => arguments[if as_bool(0) { 1 } else { 2 }],
        };
        cache.insert(term, value);
        value
    }

    struct Input {
        assignment: HashMap<Variable, bool>,
        classes: HashMap<Term, ClassId>,
        values: HashMap<Term, GroundValue>,
        expected: bool,
    }

    fn input(fixture: &Fixture, table: &OracleTable) -> Input {
        let encoding = fixture.checked.encoding();
        let snapshot = encoding.snapshot();
        let mut values = HashMap::new();
        for assertion in snapshot.assertions() {
            oracle_value(snapshot, table, &mut values, assertion.term);
        }
        for assumption in snapshot.assumptions() {
            oracle_value(snapshot, table, &mut values, assumption.term);
        }
        let expected = snapshot
            .assertions()
            .iter()
            .all(|a| values[&a.term] == GroundValue::Bool(true))
            && snapshot
                .assumptions()
                .iter()
                .all(|a| values[&a.term] == GroundValue::Bool(true));
        let classes = values
            .iter()
            .filter_map(|(&term, &value)| match value {
                GroundValue::Bool(_) => None,
                GroundValue::Uninterpreted(class) => Some((term, class)),
            })
            .collect();
        let variables: HashSet<_> = encoding
            .clauses()
            .iter()
            .flat_map(|clause| clause.literals.iter().map(|literal| literal.variable))
            .chain(encoding.assumptions().iter().map(|a| a.literal.variable))
            .chain(
                encoding
                    .theory_atoms()
                    .iter()
                    .copied()
                    .map(Variable::Theory),
            )
            .collect();
        let assignment = variables
            .into_iter()
            .map(|variable| {
                let value = match variable {
                    Variable::Selector(_) => true,
                    Variable::Theory(TheoryAtom::BooleanApplication(term))
                    | Variable::Definition(term) => values[&term] == GroundValue::Bool(true),
                    Variable::Theory(TheoryAtom::Equality(left, right)) => {
                        values[&left] == values[&right]
                    }
                    Variable::DistinctPair { term, left, right } => {
                        let args = &snapshot.term(term).unwrap().arguments;
                        values[&args[left]] != values[&args[right]]
                    }
                };
                (variable, value)
            })
            .collect();
        Input {
            assignment,
            classes,
            values,
            expected,
        }
    }

    fn valid() -> (Fixture, Input) {
        let fixture = fixture();
        let names = fixture.names;
        let mut table = table(
            names,
            2,
            (1 << 2) | (1 << 3) | (1 << 4) | (1 << 5) | (1 << 7) | (1 << 9) | (1 << 10),
        );
        let u0 = GroundValue::Uninterpreted(ClassId {
            sort: names.sort,
            ordinal: 10,
        });
        let u1 = GroundValue::Uninterpreted(ClassId {
            sort: names.sort,
            ordinal: 11,
        });
        table.rows.insert((names.a_decl, vec![]), u0);
        table.rows.insert((names.b_decl, vec![]), u0);
        table.rows.insert((names.f, vec![u0]), u1);
        table
            .rows
            .insert((names.p, vec![u0]), GroundValue::Bool(true));
        table
            .rows
            .insert((names.h, vec![GroundValue::Bool(true)]), u1);
        table
            .rows
            .insert((names.c_decl, vec![]), GroundValue::Bool(true));
        let input = input(&fixture, &table);
        assert!(input.expected);
        (fixture, input)
    }

    fn reconcile_equalities(
        checked: &CheckedEncoding,
        assignment: &mut HashMap<Variable, bool>,
        classes: &HashMap<Term, ClassId>,
        values: &HashMap<Term, GroundValue>,
    ) {
        let value = |term| match values[&term] {
            GroundValue::Bool(value) => GroundValue::Bool(value),
            GroundValue::Uninterpreted(_) => GroundValue::Uninterpreted(classes[&term]),
        };
        for &atom in checked.encoding().theory_atoms() {
            if let TheoryAtom::Equality(left, right) = atom {
                assignment.insert(Variable::Theory(atom), value(left) == value(right));
            }
        }
    }

    #[test]
    fn owned_typed_candidate_survives_session_and_covers_boolean_arguments() {
        let (fixture, input) = valid();
        let names = fixture.names;
        let candidate =
            SmtCandidate::from_partition(fixture.checked, input.assignment, input.classes).unwrap();
        assert_eq!(candidate.value(names.a), candidate.value(names.b));
        assert_eq!(candidate.value(names.fa), candidate.value(names.fb));
        assert_eq!(candidate.value(names.pa), Some(GroundValue::Bool(true)));
        assert_eq!(candidate.value(names.pa), candidate.value(names.pb));
        assert_eq!(candidate.value(names.h_true), candidate.value(names.h_pa));
        assert_eq!(candidate.value(names.nested), candidate.value(names.inner));
        assert_eq!(candidate.value(names.c), Some(GroundValue::Bool(true)));
        assert_eq!(candidate.value(names.eq_ab), Some(GroundValue::Bool(true)));
        assert_eq!(
            candidate.value(names.distinct_ab),
            Some(GroundValue::Bool(false))
        );
        assert_eq!(candidate.values().count(), input.values.len());
        assert_eq!(
            candidate
                .checked()
                .encoding()
                .snapshot()
                .term(names.a)
                .unwrap()
                .sort,
            names.sort
        );
        assert!(
            candidate.assignment()[&Variable::Theory(TheoryAtom::BooleanApplication(names.pa))],
        );
    }

    #[test]
    fn controlled_partition_stops_after_reachability_and_keeps_invalid_distinct() {
        let (fixture, input) = valid();
        let limits = CheckLimits {
            timeout: Some(Duration::from_secs(1)),
            ..CheckLimits::default()
        };
        let calls = Rc::new(Cell::new(0));
        let clock = {
            let calls = Rc::clone(&calls);
            move || {
                calls.set(calls.get() + 1);
                Duration::ZERO
            }
        };
        let control = CheckControl::with_test_clock(&limits, clock);
        let reach = reachable_terms(fixture.checked.encoding().snapshot(), Some(&control)).unwrap();
        assert!(reach.len() > 1);
        let reach_polls = calls.replace(0);
        let candidate = SmtCandidate::from_partition_controlled(
            fixture.checked.clone(),
            input.assignment.clone(),
            input.classes.clone(),
            &control,
        )
        .unwrap();
        assert_eq!(candidate.values().collect::<HashMap<_, _>>(), input.values);
        assert!(calls.get() > reach_polls + 10);

        let calls = Rc::new(Cell::new(0));
        let stop_after = reach_polls + 10;
        let control = CheckControl::with_test_clock(&limits, {
            let calls = Rc::clone(&calls);
            move || {
                let count = calls.get() + 1;
                calls.set(count);
                if count >= stop_after {
                    Duration::from_secs(1)
                } else {
                    Duration::ZERO
                }
            }
        });
        assert!(matches!(
            SmtCandidate::from_partition_controlled(
                fixture.checked.clone(),
                input.assignment.clone(),
                input.classes.clone(),
                &control,
            ),
            Err(ProducerFailure::Stopped(StopReason::TimedOut))
        ));
        assert_eq!(calls.get(), stop_after);

        let mut classes = input.classes;
        classes.remove(&fixture.names.fa);
        let control = CheckControl::new(&CheckLimits::default());
        assert!(matches!(
            SmtCandidate::from_partition_controlled(
                fixture.checked,
                input.assignment,
                classes,
                &control,
            ),
            Err(ProducerFailure::Invalid(CandidateError::MissingClass(term)))
                if term == fixture.names.fa
        ));
    }

    #[test]
    fn nested_ite_accepts_else_branch_with_distinct_branch_values() {
        let fixture = fixture_with_assumption(true);
        let names = fixture.names;
        let mut table = table(
            names,
            2,
            (1 << 2) | (1 << 3) | (1 << 4) | (1 << 5) | (1 << 9),
        );
        let u0 = GroundValue::Uninterpreted(ClassId {
            sort: names.sort,
            ordinal: 10,
        });
        let u1 = GroundValue::Uninterpreted(ClassId {
            sort: names.sort,
            ordinal: 11,
        });
        table.rows.insert((names.a_decl, vec![]), u0);
        table.rows.insert((names.b_decl, vec![]), u0);
        table.rows.insert((names.f, vec![u0]), u1);
        table
            .rows
            .insert((names.p, vec![u0]), GroundValue::Bool(true));
        table
            .rows
            .insert((names.h, vec![GroundValue::Bool(true)]), u0);
        table
            .rows
            .insert((names.c_decl, vec![]), GroundValue::Bool(false));
        let input = input(&fixture, &table);
        assert!(input.expected);
        let candidate =
            SmtCandidate::from_partition(fixture.checked, input.assignment, input.classes).unwrap();
        assert_ne!(candidate.value(names.fa), candidate.value(names.h_true));
        assert_eq!(candidate.value(names.inner), candidate.value(names.h_true));
        assert_eq!(candidate.value(names.nested), candidate.value(names.inner));
    }

    #[test]
    fn rejects_incomplete_and_inconsistent_parts_with_specific_causes() {
        let (fixture, base) = valid();
        let names = fixture.names;
        let checked = fixture.checked;
        let construct = |assignment, classes| {
            SmtCandidate::from_partition(checked.clone(), assignment, classes)
                .err()
                .unwrap()
        };

        let mut assignment = base.assignment.clone();
        assignment.remove(&Variable::Theory(TheoryAtom::BooleanApplication(names.pa)));
        assert_eq!(
            construct(assignment, base.classes.clone()),
            CandidateError::MissingVariable(Variable::Theory(TheoryAtom::BooleanApplication(
                names.pa
            )))
        );
        let mut assignment = base.assignment.clone();
        assignment.insert(Variable::Definition(names.a), true);
        assert_eq!(
            construct(assignment, base.classes.clone()),
            CandidateError::UnexpectedVariable(Variable::Definition(names.a))
        );
        let mut classes = base.classes.clone();
        classes.remove(&names.fa);
        assert_eq!(
            construct(base.assignment.clone(), classes),
            CandidateError::MissingClass(names.fa)
        );
        let mut classes = base.classes.clone();
        classes.insert(
            names.pa,
            ClassId {
                sort: names.sort,
                ordinal: 0,
            },
        );
        assert_eq!(
            construct(base.assignment.clone(), classes),
            CandidateError::UnexpectedClass(names.pa)
        );
        let mut classes = base.classes.clone();
        classes.insert(
            names.fa,
            ClassId {
                sort: names.other_sort,
                ordinal: 10,
            },
        );
        assert!(
            matches!(construct(base.assignment.clone(), classes), CandidateError::WrongClassSort { term, .. } if term == names.fa)
        );
        let mut assignment = base.assignment.clone();
        let selector = checked.encoding().assertions()[0];
        assignment.insert(selector.selector.variable, false);
        assert_eq!(
            construct(assignment, base.classes.clone()),
            CandidateError::FalseSelector(selector.id)
        );
        let mut assignment = base.assignment.clone();
        assignment.insert(
            Variable::Theory(TheoryAtom::BooleanApplication(names.c)),
            false,
        );
        assert_eq!(
            construct(assignment, base.classes.clone()),
            CandidateError::FalseAssumption(0)
        );
        let mut assignment = base.assignment.clone();
        let equality = checked
            .encoding()
            .term_literal(names.eq_ab)
            .unwrap()
            .variable;
        assignment.insert(equality, false);
        assert!(matches!(
            construct(assignment, base.classes.clone()),
            CandidateError::EqualityDisagreement(_)
        ));
        let mut assignment = base.assignment.clone();
        assignment.insert(Variable::Definition(names.distinct_ab), true);
        assert_eq!(
            construct(assignment, base.classes.clone()),
            CandidateError::BooleanTermDisagreement(names.distinct_ab)
        );
        let mut classes = base.classes.clone();
        classes.insert(
            names.fb,
            ClassId {
                sort: names.sort,
                ordinal: 25,
            },
        );
        let mut assignment = base.assignment.clone();
        reconcile_equalities(&checked, &mut assignment, &classes, &base.values);
        let error = construct(assignment, classes);
        assert!(
            matches!(error, CandidateError::CongruenceDisagreement { declaration, .. } if declaration == names.f),
            "{error:?}"
        );
        let mut assignment = base.assignment.clone();
        assignment.insert(
            Variable::Theory(TheoryAtom::BooleanApplication(names.pb)),
            false,
        );
        assert!(
            matches!(construct(assignment, base.classes.clone()), CandidateError::CongruenceDisagreement { declaration, .. } if declaration == names.p)
        );
        let mut assignment = base.assignment.clone();
        assignment.insert(
            Variable::Theory(TheoryAtom::BooleanApplication(names.q_pa)),
            false,
        );
        assert!(
            matches!(construct(assignment, base.classes.clone()), CandidateError::CongruenceDisagreement { declaration, .. } if declaration == names.q)
        );
        let mut classes = base.classes.clone();
        classes.insert(
            names.h_pa,
            ClassId {
                sort: names.sort,
                ordinal: 25,
            },
        );
        let mut assignment = base.assignment.clone();
        reconcile_equalities(&checked, &mut assignment, &classes, &base.values);
        assert!(
            matches!(construct(assignment, classes), CandidateError::CongruenceDisagreement { declaration, .. } if declaration == names.h)
        );
        let mut classes = base.classes.clone();
        classes.insert(
            names.nested,
            ClassId {
                sort: names.sort,
                ordinal: 25,
            },
        );
        assert_eq!(
            construct(base.assignment.clone(), classes),
            CandidateError::IteBranchDisagreement(names.nested)
        );
        let mut assignment = base.assignment.clone();
        let pair = *assignment
            .keys()
            .find(|variable| matches!(variable, Variable::DistinctPair { .. }))
            .unwrap();
        assignment.insert(pair, true);
        assert!(matches!(
            construct(assignment, base.classes.clone()),
            CandidateError::FalseClause(ClauseId::DistinctPair { .. })
        ));
    }

    #[test]
    fn finite_ground_uf_tables_agree_with_independent_oracle() {
        let fixture = fixture();
        for size in [1, 2] {
            let mut accepted = 0;
            let mut rejected = 0;
            for bits in 0..(1 << 11) {
                let input = input(&fixture, &table(fixture.names, size, bits));
                let actual = SmtCandidate::from_partition(
                    fixture.checked.clone(),
                    input.assignment,
                    input.classes,
                )
                .is_ok();
                assert_eq!(actual, input.expected, "domain={size}, table bits={bits}");
                if actual {
                    accepted += 1;
                } else {
                    rejected += 1;
                }
            }
            assert!(accepted > 0 && rejected > 0);
        }
    }
}
