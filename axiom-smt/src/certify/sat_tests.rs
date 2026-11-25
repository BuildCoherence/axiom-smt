use std::cell::Cell;
use std::rc::Rc;
use std::time::Duration;

use crate::check_control::{CheckControl, StopReason};
use crate::command::execute;
use crate::query::{
    Assumption, CancellationToken, CaptureInputs, CheckLimits, LiveSignature, QuerySnapshot,
    SessionConfig,
};
use crate::reader::{ReadOutcome, SExprReader};
use crate::session::{AssertionId, Session};
use crate::term::{Context, Declaration, Operator, Sort, Term};

use super::candidate::{CandidateBuilder, CompletedCandidate, ExactValue, FunctionRow, ValueRef};
use super::qf_uf::{
    check_qf_uf, CandidateError, Certification, CertifierFailure, CertifierIncomplete,
};

fn check(
    snapshot: &QuerySnapshot,
    candidate: CompletedCandidate,
) -> Result<Certification, CertifierFailure> {
    check_qf_uf(snapshot, candidate, &CheckControl::new(snapshot.limits()))
}

fn rejected(snapshot: &QuerySnapshot, candidate: CompletedCandidate) -> CandidateError {
    match check(snapshot, candidate) {
        Err(CertifierFailure::Rejected(error)) => error,
        other => panic!("expected candidate rejection, got {other:?}"),
    }
}

fn construct(session: &mut Session, operator: Operator, arguments: &[Term]) -> Term {
    session.construct(operator, arguments).unwrap()
}

struct UfFixture {
    snapshot: QuerySnapshot,
    sort: Sort,
    a: Declaration,
    f: Declaration,
    p: Declaration,
    unused_constant: Declaration,
    unused_function: Declaration,
    guard: Declaration,
    a_term: Term,
    f_a: Term,
    p_f_a: Term,
    guard_term: Term,
    assertion: AssertionId,
}

fn uf_fixture() -> UfFixture {
    let mut session = Session::new();
    let sort = session.declare_sort("U").unwrap();
    let bool_sort = session.bool_sort();
    let a = session.declare("a", &[], sort).unwrap();
    let f = session.declare("f", &[sort], sort).unwrap();
    let p = session.declare("p", &[sort], bool_sort).unwrap();
    let unused_constant = session.declare("unused", &[], sort).unwrap();
    let unused_function = session.declare("unused-f", &[sort], sort).unwrap();
    let guard = session.declare("guard", &[], bool_sort).unwrap();
    let a_term = session.apply(a, &[]).unwrap();
    let f_a = session.apply(f, &[a_term]).unwrap();
    let p_f_a = session.apply(p, &[f_a]).unwrap();
    let guard_term = session.apply(guard, &[]).unwrap();
    let assertion = session.assert(p_f_a, None).unwrap();
    let snapshot = session
        .prepare_query(&[guard_term, guard_term], CheckLimits::default())
        .unwrap();
    UfFixture {
        snapshot,
        sort,
        a,
        f,
        p,
        unused_constant,
        unused_function,
        guard,
        a_term,
        f_a,
        p_f_a,
        guard_term,
        assertion,
    }
}

fn term_id(snapshot: &QuerySnapshot, term: Term) -> u32 {
    snapshot
        .term_table()
        .find(term)
        .expect("test term is present in the query")
}

fn valid_uf_candidate(fixture: &UfFixture) -> (CompletedCandidate, ValueRef) {
    let mut candidate = CandidateBuilder::new(&fixture.snapshot).unwrap();
    let false_value = candidate.value(ExactValue::Bool(false));
    let true_value = candidate.value(ExactValue::Bool(true));
    let u0 = candidate.value(ExactValue::Uninterpreted {
        sort: fixture.sort,
        ordinal: 0,
    });
    let u1 = candidate.value(ExactValue::Uninterpreted {
        sort: fixture.sort,
        ordinal: 1,
    });
    candidate.domain(fixture.sort, vec![u0, u1]);
    candidate.interpretation(fixture.a, Some(u0), vec![]);
    candidate.interpretation(fixture.f, Some(u0), vec![FunctionRow::new(vec![u0], u1)]);
    candidate.interpretation(
        fixture.p,
        Some(false_value),
        vec![FunctionRow::new(vec![u1], true_value)],
    );
    candidate.interpretation(fixture.unused_constant, Some(u1), vec![]);
    candidate.interpretation(fixture.unused_function, Some(u0), vec![]);
    candidate.interpretation(fixture.guard, Some(true_value), vec![]);
    candidate.reconstructed_term(term_id(&fixture.snapshot, fixture.a_term), u0);
    candidate.reconstructed_term(term_id(&fixture.snapshot, fixture.f_a), u1);
    candidate.reconstructed_term(term_id(&fixture.snapshot, fixture.p_f_a), true_value);
    candidate.reconstructed_term(term_id(&fixture.snapshot, fixture.guard_term), true_value);
    (candidate.finish(), true_value)
}

#[test]
fn missing_domains_report_the_first_captured_sort() {
    let mut session = Session::new();
    for index in 0..16 {
        session.declare_sort(format!("U{index}")).unwrap();
    }
    let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
    let first = snapshot.live_sorts().next().unwrap().0;
    for _ in 0..128 {
        assert_eq!(
            rejected(
                &snapshot,
                CandidateBuilder::new(&snapshot).unwrap().finish()
            ),
            CandidateError::MissingDomain(first)
        );
    }
}

#[test]
fn missing_domains_skip_present_domains_in_captured_order() {
    let mut session = Session::new();
    for index in 0..5 {
        session.declare_sort(format!("Domain{index}")).unwrap();
    }
    let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
    let sorts: Vec<_> = snapshot.live_sorts().map(|(sort, _)| sort).collect();
    for present in 0..sorts.len() {
        let mut builder = CandidateBuilder::new(&snapshot).unwrap();
        for &sort in &sorts[..present] {
            let value = builder.value(ExactValue::Uninterpreted { sort, ordinal: 0 });
            builder.domain(sort, vec![value]);
        }
        assert_eq!(
            rejected(&snapshot, builder.finish()),
            CandidateError::MissingDomain(sorts[present])
        );
    }
}

#[test]
fn qf_uf_candidate_accepts_exact_assertions_repeated_assumptions_and_boolean_uf() {
    let fixture = uf_fixture();
    let (candidate, true_value) = valid_uf_candidate(&fixture);
    let certified = match check(&fixture.snapshot, candidate).unwrap() {
        Certification::Certified(candidate) => candidate,
        other => panic!("expected certification, got {other:?}"),
    };
    assert_eq!(
        certified.exact_value(true_value),
        Some(&ExactValue::Bool(true))
    );
    assert_eq!(certified.candidate().interpretations().len(), 6);
    assert_eq!(fixture.snapshot.assertions()[0].id, fixture.assertion);
}

#[test]
fn all_boolean_connectives_equality_distinct_and_uninterpreted_ite_evaluate_exactly() {
    let mut session = Session::new();
    let sort = session.declare_sort("U").unwrap();
    let a = session.declare("a", &[], sort).unwrap();
    let b = session.declare("b", &[], sort).unwrap();
    let a_term = session.apply(a, &[]).unwrap();
    let b_term = session.apply(b, &[]).unwrap();
    let true_term = session.bool_const(true).unwrap();
    let false_term = session.bool_const(false).unwrap();
    let not_false = construct(&mut session, Operator::Not, &[false_term]);
    let conjunction = construct(&mut session, Operator::And, &[true_term, not_false]);
    let disjunction = construct(&mut session, Operator::Or, &[false_term, true_term]);
    let implication = construct(&mut session, Operator::Implies, &[true_term, not_false]);
    let xor = construct(&mut session, Operator::Xor, &[true_term, false_term]);
    let equality = construct(&mut session, Operator::Equal, &[a_term, a_term]);
    let distinct = construct(&mut session, Operator::Distinct, &[a_term, b_term]);
    let ite = construct(&mut session, Operator::Ite, &[true_term, a_term, b_term]);
    let ite_equality = construct(&mut session, Operator::Equal, &[ite, a_term]);
    let root = construct(
        &mut session,
        Operator::And,
        &[
            not_false,
            conjunction,
            disjunction,
            implication,
            xor,
            equality,
            distinct,
            ite_equality,
        ],
    );
    session.assert(root, None).unwrap();
    let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();

    let mut candidate = CandidateBuilder::new(&snapshot).unwrap();
    let false_value = candidate.value(ExactValue::Bool(false));
    let true_value = candidate.value(ExactValue::Bool(true));
    let u0 = candidate.value(ExactValue::Uninterpreted { sort, ordinal: 0 });
    let u1 = candidate.value(ExactValue::Uninterpreted { sort, ordinal: 1 });
    candidate.domain(sort, vec![u0, u1]);
    candidate.interpretation(a, Some(u0), vec![]);
    candidate.interpretation(b, Some(u1), vec![]);
    for (term, value) in [
        (a_term, u0),
        (b_term, u1),
        (true_term, true_value),
        (false_term, false_value),
        (not_false, true_value),
        (conjunction, true_value),
        (disjunction, true_value),
        (implication, true_value),
        (xor, true_value),
        (equality, true_value),
        (distinct, true_value),
        (ite, u0),
        (ite_equality, true_value),
        (root, true_value),
    ] {
        candidate.reconstructed_term(term_id(&snapshot, term), value);
    }

    assert!(matches!(
        check(&snapshot, candidate.finish()),
        Ok(Certification::Certified(_))
    ));
}

#[test]
fn false_assertion_reports_id_and_false_assumption_reports_ordinal() {
    let mut assertion_session = Session::new();
    let false_term = assertion_session.bool_const(false).unwrap();
    let assertion = assertion_session.assert(false_term, None).unwrap();
    let assertion_snapshot = assertion_session
        .prepare_query(&[], CheckLimits::default())
        .unwrap();
    let mut assertion_candidate = CandidateBuilder::new(&assertion_snapshot).unwrap();
    let false_value = assertion_candidate.value(ExactValue::Bool(false));
    assertion_candidate.reconstructed_term(term_id(&assertion_snapshot, false_term), false_value);
    assert_eq!(
        rejected(&assertion_snapshot, assertion_candidate.finish()),
        CandidateError::FalseAssertion(assertion)
    );

    let mut assumption_session = Session::new();
    let bool_sort = assumption_session.bool_sort();
    let predicate = assumption_session.declare("p", &[], bool_sort).unwrap();
    let false_term = assumption_session.apply(predicate, &[]).unwrap();
    let assumption_snapshot = assumption_session
        .prepare_query(&[false_term], CheckLimits::default())
        .unwrap();
    let mut assumption_candidate = CandidateBuilder::new(&assumption_snapshot).unwrap();
    let false_value = assumption_candidate.value(ExactValue::Bool(false));
    assumption_candidate.interpretation(predicate, Some(false_value), vec![]);
    assumption_candidate.reconstructed_term(term_id(&assumption_snapshot, false_term), false_value);
    assert_eq!(
        rejected(&assumption_snapshot, assumption_candidate.finish()),
        CandidateError::FalseAssumption(0)
    );
}

#[test]
fn unused_sorts_and_declarations_require_explicit_total_values() {
    let mut sort_session = Session::new();
    let sort = sort_session.declare_sort("Unused").unwrap();
    let sort_snapshot = sort_session
        .prepare_query(&[], CheckLimits::default())
        .unwrap();
    assert_eq!(
        rejected(
            &sort_snapshot,
            CandidateBuilder::new(&sort_snapshot).unwrap().finish()
        ),
        CandidateError::MissingDomain(sort)
    );

    let mut declaration_session = Session::new();
    let declaration = declaration_session
        .declare("unused", &[], declaration_session.bool_sort())
        .unwrap();
    let declaration_snapshot = declaration_session
        .prepare_query(&[], CheckLimits::default())
        .unwrap();
    assert_eq!(
        rejected(
            &declaration_snapshot,
            CandidateBuilder::new(&declaration_snapshot)
                .unwrap()
                .finish()
        ),
        CandidateError::MissingDeclarationValue(declaration)
    );

    let mut missing_default = CandidateBuilder::new(&declaration_snapshot).unwrap();
    missing_default.value(ExactValue::Bool(true));
    missing_default.interpretation(declaration, None, vec![]);
    assert_eq!(
        rejected(&declaration_snapshot, missing_default.finish()),
        CandidateError::MissingDefault(declaration)
    );
}

#[test]
fn duplicate_or_conflicting_function_rows_reject() {
    let mut session = Session::new();
    let bool_sort = session.bool_sort();
    let function = session.declare("f", &[bool_sort], bool_sort).unwrap();
    let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
    let mut candidate = CandidateBuilder::new(&snapshot).unwrap();
    let false_value = candidate.value(ExactValue::Bool(false));
    let true_value = candidate.value(ExactValue::Bool(true));
    candidate.interpretation(
        function,
        Some(false_value),
        vec![
            FunctionRow::new(vec![true_value], false_value),
            FunctionRow::new(vec![true_value], true_value),
        ],
    );
    assert_eq!(
        rejected(&snapshot, candidate.finish()),
        CandidateError::InconsistentFunctionTable(function)
    );
}

#[test]
fn alien_candidate_value_rejects_even_when_exact_value_matches() {
    let mut session = Session::new();
    let true_term = session.bool_const(true).unwrap();
    session.assert(true_term, None).unwrap();
    let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();

    let mut foreign = CandidateBuilder::new(&snapshot).unwrap();
    let alien_true = foreign.value(ExactValue::Bool(true));
    let mut candidate = CandidateBuilder::new(&snapshot).unwrap();
    candidate.reconstructed_term(term_id(&snapshot, true_term), alien_true);
    assert_eq!(
        rejected(&snapshot, candidate.finish()),
        CandidateError::AlienAbstractValue(alien_true)
    );
}

#[test]
fn missing_duplicate_or_inconsistent_reconstructed_term_value_rejects() {
    let mut session = Session::new();
    let true_term = session.bool_const(true).unwrap();
    session.assert(true_term, None).unwrap();
    let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();

    let mut missing = CandidateBuilder::new(&snapshot).unwrap();
    missing.value(ExactValue::Bool(true));
    assert_eq!(
        rejected(&snapshot, missing.finish()),
        CandidateError::MissingTermValue(true_term)
    );

    let mut duplicate = CandidateBuilder::new(&snapshot).unwrap();
    let true_value = duplicate.value(ExactValue::Bool(true));
    duplicate.reconstructed_term(term_id(&snapshot, true_term), true_value);
    duplicate.reconstructed_term(term_id(&snapshot, true_term), true_value);
    assert_eq!(
        rejected(&snapshot, duplicate.finish()),
        CandidateError::DuplicateTermValue(true_term)
    );

    let mut inconsistent = CandidateBuilder::new(&snapshot).unwrap();
    inconsistent.value(ExactValue::Bool(true));
    let false_value = inconsistent.value(ExactValue::Bool(false));
    inconsistent.reconstructed_term(term_id(&snapshot, true_term), false_value);
    assert_eq!(
        rejected(&snapshot, inconsistent.finish()),
        CandidateError::InconsistentTermValue(true_term)
    );
}

#[test]
fn reconstructed_term_value_outside_the_query_terms_rejects() {
    let mut session = Session::new();
    for source in [
        "(declare-fun p () Bool)",
        "(define-fun discard ((x Bool)) Bool true)",
        "(assert (discard (not p)))",
    ] {
        let mut reader = SExprReader::new("candidate.smt2");
        reader.feed(source.as_bytes()).unwrap();
        reader.finish();
        let ReadOutcome::Item(form) = reader.next_form().unwrap() else {
            panic!("expected command form")
        };
        execute(&mut session, form, CheckLimits::default()).unwrap();
    }
    let p = session.lookup_declaration("p").unwrap();
    let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
    let table = snapshot.term_table();
    assert!(table.len() > table.query_len());
    let source_only = table.query_len() as u32;

    let mut extra = CandidateBuilder::new(&snapshot).unwrap();
    let value = extra.value(ExactValue::Bool(true));
    extra.interpretation(p, Some(value), vec![]);
    extra.reconstructed_term(source_only, value);
    assert_eq!(
        rejected(&snapshot, extra.finish()),
        CandidateError::ExtraTermValue(table.node(source_only).term)
    );

    let mut beyond = CandidateBuilder::new(&snapshot).unwrap();
    let value = beyond.value(ExactValue::Bool(true));
    beyond.interpretation(p, Some(value), vec![]);
    beyond.reconstructed_term(table.len() as u32, value);
    assert_eq!(
        rejected(&snapshot, beyond.finish()),
        CandidateError::WrongCapture
    );
}

#[test]
fn reconstructed_term_values_land_at_their_table_slots() {
    let fixture = uf_fixture();
    let snapshot = &fixture.snapshot;
    let mut candidate = CandidateBuilder::new(snapshot).unwrap();
    let u0 = candidate.value(ExactValue::Uninterpreted {
        sort: fixture.sort,
        ordinal: 0,
    });
    let u1 = candidate.value(ExactValue::Uninterpreted {
        sort: fixture.sort,
        ordinal: 1,
    });
    candidate.domain(fixture.sort, vec![u0, u1]);
    let true_value = candidate.value(ExactValue::Bool(true));
    let false_value = candidate.value(ExactValue::Bool(false));
    candidate.interpretation(fixture.a, Some(u0), vec![]);
    candidate.interpretation(fixture.f, Some(u0), vec![FunctionRow::new(vec![u0], u1)]);
    candidate.interpretation(
        fixture.p,
        Some(false_value),
        vec![FunctionRow::new(vec![u1], true_value)],
    );
    candidate.interpretation(fixture.unused_constant, Some(u1), vec![]);
    candidate.interpretation(fixture.unused_function, Some(u0), vec![]);
    candidate.interpretation(fixture.guard, Some(true_value), vec![]);
    let id_a = term_id(snapshot, fixture.a_term);
    let id_f_a = term_id(snapshot, fixture.f_a);
    assert_ne!(
        id_a, id_f_a,
        "distinct query terms occupy distinct table slots"
    );
    candidate.reconstructed_term(id_a, u0);
    candidate.reconstructed_term(id_f_a, u1);
    let finished = candidate.finish();
    assert_eq!(
        finished.reconstructed_terms(),
        &[(id_a, u0), (id_f_a, u1)],
        "each value lands at its own table slot, not a neighbouring one"
    );
}

#[test]
fn value_table_index_round_trips_at_first_and_last_entry() {
    let fixture = uf_fixture();
    let (candidate, _true_value) = valid_uf_candidate(&fixture);
    let count = candidate.values().len();
    assert!(
        count >= 2,
        "the fixture value table has first and last entries"
    );
    for id in [0, count - 1] {
        let original = ValueRef::at(&candidate, id);
        let restored = ValueRef::at(&candidate, original.table_index() as usize);
        assert_eq!(
            restored, original,
            "the value index round-trips at the first and last entry, not off by one"
        );
    }
}

#[test]
fn uninterpreted_value_merged_with_another_terms_value_rejects() {
    let fixture = uf_fixture();
    let snapshot = &fixture.snapshot;
    let mut candidate = CandidateBuilder::new(snapshot).unwrap();
    let false_value = candidate.value(ExactValue::Bool(false));
    let true_value = candidate.value(ExactValue::Bool(true));
    let u0 = candidate.value(ExactValue::Uninterpreted {
        sort: fixture.sort,
        ordinal: 0,
    });
    let u1 = candidate.value(ExactValue::Uninterpreted {
        sort: fixture.sort,
        ordinal: 1,
    });
    candidate.domain(fixture.sort, vec![u0, u1]);
    candidate.interpretation(fixture.a, Some(u0), vec![]);
    candidate.interpretation(fixture.f, Some(u0), vec![FunctionRow::new(vec![u0], u1)]);
    candidate.interpretation(
        fixture.p,
        Some(false_value),
        vec![FunctionRow::new(vec![u1], true_value)],
    );
    candidate.interpretation(fixture.unused_constant, Some(u1), vec![]);
    candidate.interpretation(fixture.unused_function, Some(u0), vec![]);
    candidate.interpretation(fixture.guard, Some(true_value), vec![]);
    // f_a takes u0 — merged with a's value instead of the row's result u1.
    candidate.reconstructed_term(term_id(snapshot, fixture.a_term), u0);
    candidate.reconstructed_term(term_id(snapshot, fixture.f_a), u0);
    candidate.reconstructed_term(term_id(snapshot, fixture.p_f_a), true_value);
    candidate.reconstructed_term(term_id(snapshot, fixture.guard_term), true_value);
    assert_eq!(
        rejected(snapshot, candidate.finish()),
        CandidateError::InconsistentTermValue(fixture.f_a)
    );
}

#[test]
fn candidate_is_bound_to_one_exact_capture() {
    let mut first = Session::new();
    let first_true = first.bool_const(true).unwrap();
    first.assert(first_true, None).unwrap();
    let first_snapshot = first.prepare_query(&[], CheckLimits::default()).unwrap();
    let mut candidate = CandidateBuilder::new(&first_snapshot).unwrap();
    let true_value = candidate.value(ExactValue::Bool(true));
    candidate.reconstructed_term(term_id(&first_snapshot, first_true), true_value);

    let mut second = Session::new();
    let second_true = second.bool_const(true).unwrap();
    second.assert(second_true, None).unwrap();
    let second_snapshot = second.prepare_query(&[], CheckLimits::default()).unwrap();
    assert_eq!(
        rejected(&second_snapshot, candidate.finish()),
        CandidateError::WrongCapture
    );
}

#[test]
fn deep_qf_uf_term_table_is_iterative_and_cancellable() {
    let mut session = Session::new();
    let true_term = session.bool_const(true).unwrap();
    let mut terms = vec![true_term];
    let mut root = true_term;
    for _ in 0..4096 {
        root = construct(&mut session, Operator::And, &[root, true_term]);
        terms.push(root);
    }
    session.assert(root, None).unwrap();
    let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
    let mut candidate = CandidateBuilder::new(&snapshot).unwrap();
    let true_value = candidate.value(ExactValue::Bool(true));
    for term in terms.iter().copied() {
        candidate.reconstructed_term(term_id(&snapshot, term), true_value);
    }
    assert!(matches!(
        check(&snapshot, candidate.finish()),
        Ok(Certification::Certified(_))
    ));

    let token = CancellationToken::new();
    let limits = CheckLimits {
        cancellation: Some(token.clone()),
        ..CheckLimits::default()
    };
    let snapshot = session.prepare_query(&[], limits).unwrap();
    let mut candidate = CandidateBuilder::new(&snapshot).unwrap();
    let true_value = candidate.value(ExactValue::Bool(true));
    for term in terms {
        candidate.reconstructed_term(term_id(&snapshot, term), true_value);
    }
    token.cancel();
    assert!(matches!(
        check(&snapshot, candidate.finish()),
        Err(CertifierFailure::Stopped(StopReason::Cancelled))
    ));
}

#[test]
fn incomplete_reasoning_is_distinct_from_candidate_rejection() {
    let mut session = Session::new();
    let true_term = session.bool_const(true).unwrap();
    let incomplete =
        Certification::Incomplete(CertifierIncomplete::QuantifiedSatisfaction(true_term));
    assert!(matches!(
        incomplete,
        Certification::Incomplete(CertifierIncomplete::QuantifiedSatisfaction(term))
            if term == true_term
    ));
}

fn uninterpreted_values(candidate: &mut CandidateBuilder, sort: Sort, count: u32) -> Vec<ValueRef> {
    (0..count)
        .map(|ordinal| candidate.value(ExactValue::Uninterpreted { sort, ordinal }))
        .collect()
}

#[test]
fn repeated_exact_value_rejects_at_its_second_occurrence() {
    let fixture = uf_fixture();
    let mut candidate = CandidateBuilder::new(&fixture.snapshot).unwrap();
    candidate.value(ExactValue::Bool(false));
    candidate.value(ExactValue::Bool(true));
    uninterpreted_values(&mut candidate, fixture.sort, 3);
    let repeated = candidate.value(ExactValue::Uninterpreted {
        sort: fixture.sort,
        ordinal: 1,
    });
    candidate.value(ExactValue::Uninterpreted {
        sort: fixture.sort,
        ordinal: 0,
    });
    assert_eq!(
        rejected(&fixture.snapshot, candidate.finish()),
        CandidateError::DuplicateExactValue(repeated)
    );

    let mut candidate = CandidateBuilder::new(&fixture.snapshot).unwrap();
    candidate.value(ExactValue::Bool(true));
    candidate.value(ExactValue::Bool(false));
    let repeated = candidate.value(ExactValue::Bool(true));
    assert_eq!(
        rejected(&fixture.snapshot, candidate.finish()),
        CandidateError::DuplicateExactValue(repeated)
    );
}

#[test]
fn domain_lists_each_uninterpreted_value_exactly_once() {
    let fixture = uf_fixture();
    let listing = |members: &dyn Fn(&[ValueRef], ValueRef) -> Vec<ValueRef>| {
        let mut candidate = CandidateBuilder::new(&fixture.snapshot).unwrap();
        let true_value = candidate.value(ExactValue::Bool(true));
        let values = uninterpreted_values(&mut candidate, fixture.sort, 4);
        candidate.domain(fixture.sort, members(&values, true_value));
        (rejected(&fixture.snapshot, candidate.finish()), values)
    };

    for repeated in [0, 3] {
        let (error, _) = listing(&|values, _| {
            let mut members = values.to_vec();
            members.push(values[repeated]);
            members
        });
        assert_eq!(error, CandidateError::DuplicateDomainMember(fixture.sort));
    }
    for unlisted in [0, 2, 3] {
        let (error, values) = listing(&|values, _| {
            let mut members = values.to_vec();
            members.remove(unlisted);
            members
        });
        assert_eq!(error, CandidateError::ValueOutsideDomain(values[unlisted]));
    }
    let (error, _) = listing(&|values, true_value| vec![values[0], true_value]);
    assert_eq!(
        error,
        CandidateError::WrongValueSort {
            expected: fixture.sort,
            actual: fixture.snapshot.bool_sort(),
        }
    );
}

#[test]
fn domain_member_of_another_candidate_rejects_whatever_its_index() {
    let fixture = uf_fixture();
    let mut foreign = CandidateBuilder::new(&fixture.snapshot).unwrap();
    let foreign_values = uninterpreted_values(&mut foreign, fixture.sort, 9);
    for alien in [foreign_values[0], foreign_values[8]] {
        let mut candidate = CandidateBuilder::new(&fixture.snapshot).unwrap();
        let own = uninterpreted_values(&mut candidate, fixture.sort, 1);
        candidate.domain(fixture.sort, vec![own[0], alien]);
        assert_eq!(
            rejected(&fixture.snapshot, candidate.finish()),
            CandidateError::AlienAbstractValue(alien)
        );
    }
}

fn many_sorts() -> (QuerySnapshot, Vec<Sort>) {
    let mut session = Session::new();
    let sorts = (0..6)
        .map(|index| session.declare_sort(format!("S{index}")).unwrap())
        .collect();
    let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
    (snapshot, sorts)
}

#[test]
fn values_of_many_live_sorts_certify_in_rotation_and_in_runs() {
    let (snapshot, sorts) = many_sorts();
    let rotation: Vec<(usize, u32)> = (0..3)
        .flat_map(|ordinal| (0..sorts.len()).map(move |index| (index, ordinal)))
        .collect();
    let runs: Vec<(usize, u32)> = (0..sorts.len())
        .flat_map(|index| (0..3).map(move |ordinal| (index, ordinal)))
        .collect();
    for order in [rotation, runs] {
        let mut candidate = CandidateBuilder::new(&snapshot).unwrap();
        let mut members = vec![Vec::new(); sorts.len()];
        for (index, ordinal) in order {
            members[index].push(candidate.value(ExactValue::Uninterpreted {
                sort: sorts[index],
                ordinal,
            }));
        }
        for (&sort, members) in sorts.iter().zip(members) {
            candidate.domain(sort, members);
        }
        assert!(matches!(
            check(&snapshot, candidate.finish()),
            Ok(Certification::Certified(_))
        ));
    }
}

#[test]
fn value_of_a_sort_outside_the_live_signature_rejects_wherever_it_appears() {
    let (snapshot, sorts) = many_sorts();
    let alien = Session::new().declare_sort("Alien").unwrap();
    for position in [0, 1, sorts.len(), 2 * sorts.len()] {
        let mut candidate = CandidateBuilder::new(&snapshot).unwrap();
        for index in 0..=2 * sorts.len() {
            if index == position {
                candidate.value(ExactValue::Uninterpreted {
                    sort: alien,
                    ordinal: 0,
                });
            }
            if index < 2 * sorts.len() {
                candidate.value(ExactValue::Uninterpreted {
                    sort: sorts[index % sorts.len()],
                    ordinal: (index / sorts.len()) as u32,
                });
            }
        }
        assert_eq!(
            rejected(&snapshot, candidate.finish()),
            CandidateError::UnknownValueSort(alien)
        );
    }
}

#[test]
fn uninterpreted_value_of_the_boolean_sort_rejects_as_an_unknown_value_sort() {
    let fixture = uf_fixture();
    let bool_sort = fixture.snapshot.bool_sort();
    for preceding in [0, 3] {
        let mut candidate = CandidateBuilder::new(&fixture.snapshot).unwrap();
        uninterpreted_values(&mut candidate, fixture.sort, preceding);
        candidate.value(ExactValue::Uninterpreted {
            sort: bool_sort,
            ordinal: 0,
        });
        assert_eq!(
            rejected(&fixture.snapshot, candidate.finish()),
            CandidateError::UnknownValueSort(bool_sort)
        );
    }
}

#[test]
fn value_of_a_sort_popped_since_an_earlier_check_rejects() {
    let mut session = Session::new();
    session.push(1).unwrap();
    let popped = session.declare_sort("U").unwrap();
    let scoped = session.prepare_query(&[], CheckLimits::default()).unwrap();
    let mut candidate = CandidateBuilder::new(&scoped).unwrap();
    let member = candidate.value(ExactValue::Uninterpreted {
        sort: popped,
        ordinal: 0,
    });
    candidate.domain(popped, vec![member]);
    assert!(matches!(
        check(&scoped, candidate.finish()),
        Ok(Certification::Certified(_))
    ));
    session.pop(1).unwrap();

    let redeclared = session.declare_sort("U").unwrap();
    let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
    let mut candidate = CandidateBuilder::new(&snapshot).unwrap();
    let member = candidate.value(ExactValue::Uninterpreted {
        sort: redeclared,
        ordinal: 0,
    });
    candidate.value(ExactValue::Uninterpreted {
        sort: popped,
        ordinal: 0,
    });
    candidate.domain(redeclared, vec![member]);
    assert_eq!(
        rejected(&snapshot, candidate.finish()),
        CandidateError::UnknownValueSort(popped)
    );
}

#[test]
fn value_of_a_sort_retired_by_reset_rejects_beside_its_successor() {
    let mut session = Session::new();
    let retired = session.declare_sort("U").unwrap();
    session.reset().unwrap();
    let successor = session.declare_sort("U").unwrap();
    let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
    let mut candidate = CandidateBuilder::new(&snapshot).unwrap();
    let member = candidate.value(ExactValue::Uninterpreted {
        sort: successor,
        ordinal: 0,
    });
    candidate.value(ExactValue::Uninterpreted {
        sort: retired,
        ordinal: 0,
    });
    candidate.domain(successor, vec![member]);
    assert_eq!(
        rejected(&snapshot, candidate.finish()),
        CandidateError::UnknownValueSort(retired)
    );
}

#[test]
fn string_sort_among_live_sorts_in_a_signature_or_under_a_term_is_incomplete() {
    let mut context = Context::new();
    let bool_sort = context.bool_sort();
    let first = context.fresh_sort("U").unwrap();
    let second = context.fresh_sort("V").unwrap();
    let (string, _) = context.string_reglan_sorts().unwrap();
    let plain = context
        .declare("plain", &[first, second], bool_sort)
        .unwrap();
    let over_string = context
        .declare("over-string", &[first, string], second)
        .unwrap();
    let text = context.declare("text", &[], string).unwrap();
    let text_term = context.apply(text, &[]).unwrap();
    let same_text = context.equal(text_term, text_term).unwrap();
    let capture = |sorts: Vec<Sort>, declarations: Vec<Declaration>, assumptions: Vec<Term>| {
        QuerySnapshot::capture(
            &context,
            CaptureInputs {
                scope: None,
                assertion_depths: Vec::new(),
                generation: 0,
                assertions: Vec::new(),
                assumption_sources: vec![None; assumptions.len()],
                assumptions: assumptions
                    .into_iter()
                    .map(|term| Assumption {
                        term,
                        atom: term,
                        negated: false,
                    })
                    .collect(),
                config: SessionConfig::default(),
                limits: CheckLimits::default(),
                signature: LiveSignature {
                    sorts,
                    declarations,
                    ..LiveSignature::default()
                },
            },
        )
        .unwrap()
    };
    for snapshot in [
        capture(vec![first, second, string], vec![plain], vec![]),
        capture(vec![first, second], vec![plain, over_string], vec![]),
        capture(vec![first, second], vec![plain], vec![same_text]),
    ] {
        let candidate = CandidateBuilder::new(&snapshot).unwrap().finish();
        assert!(matches!(
            check(&snapshot, candidate),
            Ok(Certification::Incomplete(CertifierIncomplete::UnsupportedSort(sort)))
                if sort == string
        ));
    }
}

fn conjunction_chain(depth: usize) -> (QuerySnapshot, Vec<Term>) {
    let mut session = Session::new();
    let true_term = session.bool_const(true).unwrap();
    let mut terms = vec![true_term];
    for _ in 0..depth {
        let longer = construct(
            &mut session,
            Operator::And,
            &[terms[terms.len() - 1], true_term],
        );
        terms.push(longer);
    }
    session.assert(terms[terms.len() - 1], None).unwrap();
    let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
    (snapshot, terms)
}

fn all_true(snapshot: &QuerySnapshot, terms: &[Term]) -> CompletedCandidate {
    let mut candidate = CandidateBuilder::new(snapshot).unwrap();
    let true_value = candidate.value(ExactValue::Bool(true));
    for &term in terms {
        candidate.reconstructed_term(term_id(snapshot, term), true_value);
    }
    candidate.finish()
}

/// A control whose clock counts its readings and reports the timeout from reading `stop_at` on.
fn counting_control(stop_at: usize) -> (CheckControl, Rc<Cell<usize>>) {
    let limits = CheckLimits {
        timeout: Some(Duration::from_nanos(1)),
        ..CheckLimits::default()
    };
    let calls = Rc::new(Cell::new(0));
    let control = CheckControl::with_test_clock(&limits, {
        let calls = Rc::clone(&calls);
        move || {
            let count = calls.get() + 1;
            calls.set(count);
            if count >= stop_at {
                Duration::from_nanos(1)
            } else {
                Duration::ZERO
            }
        }
    });
    (control, calls)
}

#[test]
fn timeout_that_falls_due_at_the_last_poll_stops_a_long_check() {
    let (snapshot, terms) = conjunction_chain(4096);
    let (counting, calls) = counting_control(usize::MAX);
    assert!(matches!(
        check_qf_uf(&snapshot, all_true(&snapshot, &terms), &counting),
        Ok(Certification::Certified(_))
    ));
    let stop_at = calls.get();
    assert!(stop_at > 1);

    let (stopped, stopped_calls) = counting_control(stop_at);
    assert!(matches!(
        check_qf_uf(&snapshot, all_true(&snapshot, &terms), &stopped),
        Err(CertifierFailure::Stopped(StopReason::TimedOut))
    ));
    assert_eq!(stopped_calls.get(), stop_at);
}

#[test]
fn long_check_reads_the_clock_once_per_1024_visits() {
    let (snapshot, terms) = conjunction_chain(349_524);
    let (counting, calls) = counting_control(usize::MAX);
    assert!(matches!(
        check_qf_uf(&snapshot, all_true(&snapshot, &terms), &counting),
        Ok(Certification::Certified(_))
    ));
    // Three visits a term and three more: 1,048,578 visits, read at the first and at every 1,024th after it.
    assert_eq!(calls.get(), 1_025);
}
