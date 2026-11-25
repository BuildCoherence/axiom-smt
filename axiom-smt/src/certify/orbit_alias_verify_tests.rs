//! Checked Boolean aliases beside orbit restrictions: an alias is admitted only for an identity
//! that holds in every interpretation, lives for one check, and never changes what a range, a
//! restriction clause or a permuted term is read as.

use super::super::{CertificateBuilder, QfUfOrbitPermutationV1};
use super::*;
use crate::query::CheckLimits;
use crate::session::Session;
use crate::term::{Declaration, Term};

fn lit(variable: u32, positive: bool) -> SatLiteral {
    SatLiteral { variable, positive }
}

fn accept(checker: &mut CertificateChecker<'_>, step: CertificateStep) -> AcceptedStepId {
    match checker.submit(step) {
        CertificateOutcome::Accepted(handle) => handle,
        outcome => panic!("expected accepted certificate step, got {outcome:?}"),
    }
}

fn start(snapshot: &QuerySnapshot) -> (CertificateBuilder, CertificateChecker<'_>) {
    let builder = CertificateBuilder::new(snapshot).unwrap();
    let checker = CertificateChecker::new_lemma(snapshot, builder.binding().clone()).unwrap();
    (builder, checker)
}

#[derive(Clone, Copy)]
struct Base {
    sort: Sort,
    a_declaration: Declaration,
    a: Term,
    b: Term,
    c: Term,
    x: Term,
    y: Term,
    p: Term,
    q: Term,
    r: Term,
    g: Declaration,
    pred: Declaration,
    truth: Term,
    falsity: Term,
    not_true: Term,
    equal_xa: Term,
    range_x: Term,
}

fn base(session: &mut Session) -> Base {
    let sort = session.declare_sort("U").unwrap();
    let bool_sort = session.bool_sort();
    let constant = |session: &mut Session, name: &str| {
        let declaration = session.declare(name, &[], sort).unwrap();
        (declaration, session.apply(declaration, &[]).unwrap())
    };
    let (a_declaration, a) = constant(session, "a");
    let (_, b) = constant(session, "b");
    let (_, c) = constant(session, "c");
    let (_, x) = constant(session, "x");
    let (_, y) = constant(session, "y");
    let boolean = |session: &mut Session, name: &str| {
        let declaration = session.declare(name, &[], bool_sort).unwrap();
        session.apply(declaration, &[]).unwrap()
    };
    let p = boolean(session, "p");
    let q = boolean(session, "q");
    let r = boolean(session, "r");
    let g = session.declare("g", &[bool_sort, sort], sort).unwrap();
    let pred = session.declare("P", &[sort], bool_sort).unwrap();
    let truth = session.construct(Operator::BoolConst(true), &[]).unwrap();
    let falsity = session.construct(Operator::BoolConst(false), &[]).unwrap();
    let not_true = session.construct(Operator::Not, &[truth]).unwrap();
    let equal_xa = session.construct(Operator::Equal, &[x, a]).unwrap();
    let equal_xb = session.construct(Operator::Equal, &[x, b]).unwrap();
    let equal_xc = session.construct(Operator::Equal, &[x, c]).unwrap();
    let range_x = session
        .construct(Operator::Or, &[equal_xa, equal_xb, equal_xc])
        .unwrap();
    Base {
        sort,
        a_declaration,
        a,
        b,
        c,
        x,
        y,
        p,
        q,
        r,
        g,
        pred,
        truth,
        falsity,
        not_true,
        equal_xa,
        range_x,
    }
}

/// `(= (g (not true) a) (g false a))`: valid in every interpretation, mentions only member `a`.
fn folded_tautology(session: &mut Session, t: &Base, member: Term) -> Term {
    let left = session.apply(t.g, &[t.not_true, member]).unwrap();
    let right = session.apply(t.g, &[t.falsity, member]).unwrap();
    session.construct(Operator::Equal, &[left, right]).unwrap()
}

/// Binds SAT variable 0 to the original `true` term and establishes truth with a unit in `scope`.
fn establish_truth(
    builder: &mut CertificateBuilder,
    checker: &mut CertificateChecker<'_>,
    truth: Term,
    scope: ScopeId,
) -> AcceptedStepId {
    accept(
        checker,
        builder.step(CertificateRule::SatAtom {
            variable: 0,
            term: TermRef::Original(truth),
        }),
    );
    accept(
        checker,
        builder.step(CertificateRule::SatDefinition {
            variable: 0,
            term: TermRef::Original(truth),
            direction: DefinitionDirection::Both,
            auxiliaries: Box::new([]),
            clauses: vec![vec![lit(0, true)].into_boxed_slice()].into_boxed_slice(),
            scope,
        }),
    )
}

fn root(
    builder: &mut CertificateBuilder,
    checker: &mut CertificateChecker<'_>,
    id: AssertionId,
    term: Term,
) -> AcceptedStepId {
    accept(
        checker,
        builder.step(CertificateRule::OriginalRoot {
            occurrence: InputOccurrence::Assertion(id),
            term: TermRef::Original(term),
        }),
    )
}

fn permutation(t: &Base) -> QfUfOrbitPermutationV1 {
    QfUfOrbitPermutationV1 {
        members: [t.a, t.b, t.c].map(TermRef::Original).into(),
        transposition: [t.b, t.a, t.c].map(TermRef::Original).into(),
        cycle: [t.c, t.a, t.b].map(TermRef::Original).into(),
    }
}

/// The first restriction of a block: candidate `x`, fresh member `a`, clause `(= x a)`.
fn restriction(
    builder: &mut CertificateBuilder,
    t: &Base,
    premise: AcceptedStepId,
    clause_atom: TermRef,
) -> CertificateStep {
    let block = builder.begin_qf_uf_orbit_block_v1();
    builder.qf_uf_orbit_restriction_v1(
        block,
        0,
        permutation(t),
        premise,
        TermRef::Original(t.x),
        TermRef::Original(t.a),
        vec![Literal::positive(AtomRef::Term(clause_atom))].into_boxed_slice(),
    )
}

fn default_alias(term: TermRef, literal: SatLiteral, scope: ScopeId) -> CertificateRule {
    CertificateRule::SatDefaultEncoding {
        term,
        literal,
        direction: DefinitionDirection::Both,
        auxiliaries: Box::new([]),
        clauses: Box::new([]),
        scope,
    }
}

struct FoldFixture {
    _session: Session,
    snapshot: QuerySnapshot,
    t: Base,
    range_id: AssertionId,
}

fn fold_fixture() -> FoldFixture {
    let mut session = Session::new();
    let t = base(&mut session);
    let range_id = session.assert(t.range_x, None).unwrap();
    let fold = folded_tautology(&mut session, &t, t.a);
    session.assert(fold, None).unwrap();
    let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
    FoldFixture {
        _session: session,
        snapshot,
        t,
        range_id,
    }
}

/// The canonical form folds `(not true)` itself, so the witness is accepted with and without a
/// checked constant alias for it.
#[test]
fn folded_tautology_is_invariant_with_and_without_its_constant_alias() {
    let fixture = fold_fixture();
    let t = fixture.t;

    let (mut builder, mut checker) = start(&fixture.snapshot);
    let premise = root(&mut builder, &mut checker, fixture.range_id, t.range_x);
    let step = restriction(&mut builder, &t, premise, TermRef::Original(t.equal_xa));
    accept(&mut checker, step);

    let (mut builder, mut checker) = start(&fixture.snapshot);
    let premise = root(&mut builder, &mut checker, fixture.range_id, t.range_x);
    establish_truth(&mut builder, &mut checker, t.truth, ScopeId::FULL);
    accept(
        &mut checker,
        builder.step(CertificateRule::SatLiteralAlias {
            term: TermRef::Original(t.not_true),
            literal: lit(0, false),
        }),
    );
    let step = restriction(&mut builder, &t, premise, TermRef::Original(t.equal_xa));
    accept(&mut checker, step);
}

/// An alias and the truth unit admitted under a guarded scope stay recorded after that scope and
/// the admitting steps are deleted: `sat_literal` refuses the dead scope, and the orbit check reads
/// neither. The surviving identity `(not true) = false` holds in every interpretation.
#[test]
fn alias_outlives_its_checker_scope_and_its_step() {
    let fixture = fold_fixture();
    let t = fixture.t;
    let (mut builder, mut checker) = start(&fixture.snapshot);
    let premise = root(&mut builder, &mut checker, fixture.range_id, t.range_x);
    let (scope, guard) =
        builder.guarded_scope(vec![fixture.range_id].into_boxed_slice(), Box::new([]));
    let guard = accept(&mut checker, guard);
    let truth_step = establish_truth(&mut builder, &mut checker, t.truth, scope);
    let alias_step = accept(
        &mut checker,
        builder.step(default_alias(
            TermRef::Original(t.not_true),
            lit(0, false),
            scope,
        )),
    );
    assert_eq!(
        checker.sat_literal(TermRef::Original(t.not_true), true, scope, &[]),
        Ok(lit(0, false))
    );

    accept(
        &mut checker,
        builder.step(CertificateRule::Delete {
            steps: vec![guard, truth_step, alias_step].into_boxed_slice(),
        }),
    );
    assert!(
        checker.scope(scope).is_err(),
        "the guarded scope is retired"
    );
    assert_eq!(
        checker.sat_literal(TermRef::Original(t.not_true), true, scope, &[]),
        Err(CertificateError::AlienScope),
        "sat_literal checks the scope",
    );
    assert_eq!(
        checker.sat_variables.get(&TermRef::Original(t.not_true)),
        Some(&lit(0, false)),
        "no removal path for the alias",
    );
    assert!(checker.sat_truth_established);
    let step = restriction(&mut builder, &t, premise, TermRef::Original(t.equal_xa));
    accept(&mut checker, step);
}

struct FactFixture {
    _session: Session,
    snapshot: QuerySnapshot,
    t: Base,
    range_id: AssertionId,
    equal_ya: Term,
    equal_ab: Term,
    pred_a: Term,
    pred_b: Term,
    and_pq: Term,
    ite_pqr: Term,
}

/// Asserted facts: `p`, `q`, `(= y a)`, `(= a b)`, `(P b)`; the remaining terms are only mentioned.
fn fact_fixture() -> FactFixture {
    let mut session = Session::new();
    let t = base(&mut session);
    let range_id = session.assert(t.range_x, None).unwrap();
    let equal_ya = session.construct(Operator::Equal, &[t.y, t.a]).unwrap();
    let equal_ab = session.construct(Operator::Equal, &[t.a, t.b]).unwrap();
    let pred_a = session.apply(t.pred, &[t.a]).unwrap();
    let pred_b = session.apply(t.pred, &[t.b]).unwrap();
    let and_pq = session.construct(Operator::And, &[t.p, t.q]).unwrap();
    let ite_pqr = session.construct(Operator::Ite, &[t.p, t.q, t.r]).unwrap();
    for fact in [t.p, t.q, equal_ya, equal_ab, pred_b] {
        session.assert(fact, None).unwrap();
    }
    // Mention the remaining terms and the constants so that the snapshot captures them.
    let mention = session
        .construct(
            Operator::Or,
            &[pred_a, and_pq, ite_pqr, t.truth, t.not_true],
        )
        .unwrap();
    session.assert(mention, None).unwrap();
    let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
    FactFixture {
        _session: session,
        snapshot,
        t,
        range_id,
        equal_ya,
        equal_ab,
        pred_a,
        pred_b,
        and_pq,
        ite_pqr,
    }
}

/// Accepts every root, establishes truth and binds `q`, `r`, `(P b)`, `(= a b)`, `(= y a)`.
fn fact_prefix(fixture: &FactFixture) -> (CertificateBuilder, CertificateChecker<'_>) {
    let (mut builder, mut checker) = start(&fixture.snapshot);
    for assertion in fixture.snapshot.assertions() {
        root(&mut builder, &mut checker, assertion.id, assertion.term);
    }
    establish_truth(&mut builder, &mut checker, fixture.t.truth, ScopeId::FULL);
    for (variable, term) in [
        (1, fixture.t.q),
        (2, fixture.t.r),
        (3, fixture.pred_b),
        (4, fixture.equal_ab),
        (5, fixture.equal_ya),
    ] {
        accept(
            &mut checker,
            builder.step(CertificateRule::SatAtom {
                variable,
                term: TermRef::Original(term),
            }),
        );
    }
    (builder, checker)
}

/// No alias rule lets an asserted fact stand in for a tautology: every attempt to alias a term by
/// an identity that holds only under the assertions is rejected at admission.
#[test]
fn assertion_dependent_aliases_are_rejected_at_admission() {
    let fixture = fact_fixture();
    let t = fixture.t;
    let original = TermRef::Original;
    let attempts: Vec<(&str, bool, CertificateRule)> = vec![
        (
            "asserted atom p -> truth by literal alias",
            false,
            CertificateRule::SatLiteralAlias {
                term: original(t.p),
                literal: lit(0, true),
            },
        ),
        (
            "asserted atom p -> truth by default encoding",
            false,
            default_alias(original(t.p), lit(0, true), ScopeId::FULL),
        ),
        (
            "asserted (= y a) -> truth by reflexive equality",
            false,
            CertificateRule::SatReflexiveEquality {
                left: original(t.y),
                right: original(t.a),
                literal: lit(0, true),
            },
        ),
        (
            "asserted (= y a) -> truth by equality alias",
            false,
            CertificateRule::SatEqualityAlias {
                left: original(t.y),
                right: original(t.a),
                literal: lit(0, true),
            },
        ),
        (
            "asserted (= a b) used as congruence: (P a) -> literal of (P b)",
            false,
            CertificateRule::SatLiteralAlias {
                term: original(fixture.pred_a),
                literal: lit(3, true),
            },
        ),
        (
            "asserted p absorbed: (and p q) -> literal of q",
            true,
            CertificateRule::SatLiteralAlias {
                term: original(fixture.and_pq),
                literal: lit(1, true),
            },
        ),
        (
            "asserted p absorbed by default encoding: (and p q) -> literal of q",
            true,
            default_alias(original(fixture.and_pq), lit(1, true), ScopeId::FULL),
        ),
        (
            "asserted condition p: (ite p q r) -> literal of q",
            true,
            CertificateRule::SatLiteralAlias {
                term: original(fixture.ite_pqr),
                literal: lit(1, true),
            },
        ),
        (
            "asserted (= a b): (= y b) registered on the atom of (= y a)",
            false,
            CertificateRule::SatEqualityAlias {
                left: original(t.y),
                right: original(t.b),
                literal: lit(5, true),
            },
        ),
        (
            "unbound (= x a) -> truth by literal alias",
            false,
            CertificateRule::SatLiteralAlias {
                term: original(t.equal_xa),
                literal: lit(0, true),
            },
        ),
        (
            "SAT variable reuse: rebinding variable 1",
            false,
            CertificateRule::SatAtom {
                variable: 1,
                term: original(t.p),
            },
        ),
    ];
    for (name, bind_p, rule) in attempts {
        let (mut builder, mut checker) = fact_prefix(&fixture);
        if bind_p {
            accept(
                &mut checker,
                builder.step(CertificateRule::SatAtom {
                    variable: 6,
                    term: original(t.p),
                }),
            );
        }
        let outcome = checker.submit(builder.step(rule));
        assert_eq!(
            outcome,
            CertificateOutcome::Rejected(CertificateError::InvalidDefinition),
            "{name}",
        );
    }
}

/// The orbit check reads no alias: a non-invariant set is rejected with only admissible steps,
/// and still rejected when an assertion-dependent constant alias is forced into the private map
/// (not reachable through any certificate step).
#[test]
fn a_constant_alias_cannot_hide_an_asymmetry() {
    let fixture = principal_fixture();
    let t = fixture.t;

    let (mut builder, mut checker) = start(&fixture.snapshot);
    let premise = root(&mut builder, &mut checker, fixture.range_id, t.range_x);
    establish_truth(&mut builder, &mut checker, t.truth, ScopeId::FULL);
    let step = restriction(&mut builder, &t, premise, TermRef::Original(t.equal_xa));
    assert_eq!(
        checker.submit(step),
        CertificateOutcome::Rejected(CertificateError::InvalidSymmetryWitness),
        "(= y a) is not invariant under the orbit",
    );

    let (mut builder, mut checker) = start(&fixture.snapshot);
    let premise = root(&mut builder, &mut checker, fixture.range_id, t.range_x);
    establish_truth(&mut builder, &mut checker, t.truth, ScopeId::FULL);
    // Private-state corruption: give the asserted fact `(= y a)` the truth literal.
    checker
        .sat_variables
        .insert(TermRef::Original(fixture.equal_ya), lit(0, true));
    let step = restriction(&mut builder, &t, premise, TermRef::Original(t.equal_xa));
    assert_eq!(
        checker.submit(step),
        CertificateOutcome::Rejected(CertificateError::InvalidSymmetryWitness),
        "the orbit check reads no alias",
    );
}

/// A new check after `pop` gets a new checker: nothing of the first check's SAT bindings or
/// aliases is visible, although the folded term keeps the same handle, and a step of the first
/// check is refused.
#[test]
fn new_check_after_pop_starts_without_aliases() {
    let mut session = Session::new();
    let t = base(&mut session);
    let range_id = session.assert(t.range_x, None).unwrap();
    // Level 0 mentions `(not true)` without any orbit member, so both checks capture it.
    let shared = folded_tautology(&mut session, &t, t.x);
    session.assert(shared, None).unwrap();

    session.push(1).unwrap();
    let fold = folded_tautology(&mut session, &t, t.a);
    session.assert(fold, None).unwrap();
    let first = session.prepare_query(&[], CheckLimits::default()).unwrap();
    session.pop(1).unwrap();

    session.push(1).unwrap();
    let not_p = session.construct(Operator::Not, &[t.p]).unwrap();
    let left = session.apply(t.g, &[not_p, t.a]).unwrap();
    let right = session.apply(t.g, &[t.falsity, t.a]).unwrap();
    let asymmetric = session.construct(Operator::Equal, &[left, right]).unwrap();
    session.assert(asymmetric, None).unwrap();
    let second = session.prepare_query(&[], CheckLimits::default()).unwrap();

    // Check 1: the alias is admitted inside the pushed scope and the witness is accepted.
    let (mut first_builder, mut first_checker) = start(&first);
    let premise = root(&mut first_builder, &mut first_checker, range_id, t.range_x);
    establish_truth(
        &mut first_builder,
        &mut first_checker,
        t.truth,
        ScopeId::FULL,
    );
    accept(
        &mut first_checker,
        first_builder.step(CertificateRule::SatLiteralAlias {
            term: TermRef::Original(t.not_true),
            literal: lit(0, false),
        }),
    );
    let step = restriction(
        &mut first_builder,
        &t,
        premise,
        TermRef::Original(t.equal_xa),
    );
    accept(&mut first_checker, step);
    assert_eq!(first_checker.sat_variables.len(), 2);
    let stale_step = first_builder.step(CertificateRule::SatLiteralAlias {
        term: TermRef::Original(t.not_true),
        literal: lit(0, false),
    });

    // Check 2 (after pop): a new checker with the same term handle for `(not true)`.
    assert!(first.term(t.not_true).is_some() && second.term(t.not_true).is_some());
    let (_, mut second_checker) = start(&second);
    assert!(second_checker.sat_variables.is_empty());
    assert!(second_checker.sat_bindings.is_empty());
    assert!(second_checker.sat_equalities.is_empty());
    assert!(!second_checker.sat_truth_established);
    assert_eq!(
        second_checker.submit(stale_step),
        CertificateOutcome::Rejected(CertificateError::CheckMismatch),
        "a step of the popped check is refused",
    );

    // Check 2 with every admissible alias re-admitted: the asymmetric set is still rejected.
    let (mut builder, mut checker) = start(&second);
    let premise = root(&mut builder, &mut checker, range_id, t.range_x);
    establish_truth(&mut builder, &mut checker, t.truth, ScopeId::FULL);
    accept(
        &mut checker,
        builder.step(CertificateRule::SatLiteralAlias {
            term: TermRef::Original(t.not_true),
            literal: lit(0, false),
        }),
    );
    // `(not p)` cannot be aliased to a constant.
    let (mut probe_builder, mut probe) = start(&second);
    establish_truth(&mut probe_builder, &mut probe, t.truth, ScopeId::FULL);
    assert_eq!(
        probe.submit(probe_builder.step(CertificateRule::SatLiteralAlias {
            term: TermRef::Original(not_p),
            literal: lit(0, false),
        })),
        CertificateOutcome::Rejected(CertificateError::InvalidDefinition)
    );
    let step = restriction(&mut builder, &t, premise, TermRef::Original(t.equal_xa));
    assert_eq!(
        checker.submit(step),
        CertificateOutcome::Rejected(CertificateError::InvalidSymmetryWitness)
    );
}

/// A constant alias on a fresh term is unreachable once the fresh term is retired, and the fresh
/// identity is not handed out again.
#[test]
fn retired_fresh_alias_fails_closed() {
    let fixture = fold_fixture();
    let t = fixture.t;
    let (mut builder, mut checker) = start(&fixture.snapshot);
    establish_truth(&mut builder, &mut checker, t.truth, ScopeId::FULL);
    let (fresh, fresh_step) = builder.fresh_term(
        fixture.snapshot.bool_sort(),
        Operator::Not,
        vec![TermRef::Original(t.truth)].into_boxed_slice(),
    );
    let fresh_handle = accept(&mut checker, fresh_step);
    accept(
        &mut checker,
        builder.step(CertificateRule::SatLiteralAlias {
            term: TermRef::Fresh(fresh),
            literal: lit(0, false),
        }),
    );
    assert!(checker.orbit_term(TermRef::Fresh(fresh)).is_some());
    accept(
        &mut checker,
        builder.step(CertificateRule::Delete {
            steps: vec![fresh_handle].into_boxed_slice(),
        }),
    );
    assert!(checker.orbit_term(TermRef::Fresh(fresh)).is_none());
    assert!(checker.sat_variables.contains_key(&TermRef::Fresh(fresh)));
    let reuse = builder.step(CertificateRule::FreshTerm {
        id: fresh,
        sort: fixture.snapshot.bool_sort(),
        operator: Operator::BoolConst(true),
        arguments: Box::new([]),
    });
    assert!(matches!(
        checker.submit(reuse),
        CertificateOutcome::Rejected(CertificateError::FreshTermOutOfOrder { .. })
    ));
}

// A canonical form that read a Boolean term through the principal of its alias would accept each
// certificate below.

struct PrincipalFixture {
    _session: Session,
    snapshot: QuerySnapshot,
    t: Base,
    range_id: AssertionId,
    equal_ya: Term,
}

/// Assertions: the range of `x` and the asymmetric fact `(= y a)`.
fn principal_fixture() -> PrincipalFixture {
    let mut session = Session::new();
    let t = base(&mut session);
    let range_id = session.assert(t.range_x, None).unwrap();
    let equal_ya = session.construct(Operator::Equal, &[t.y, t.a]).unwrap();
    session.assert(equal_ya, None).unwrap();
    let mention = session
        .construct(Operator::Or, &[t.truth, t.not_true])
        .unwrap();
    session.assert(mention, None).unwrap();
    let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
    PrincipalFixture {
        _session: session,
        snapshot,
        t,
        range_id,
        equal_ya,
    }
}

/// The asymmetric assertion `(= y a)` gets a checked, valid alias whose principal is the fresh
/// term `(= y a')`, where `a'` is a fresh copy of the orbit member `a`. The orbit permutation is
/// keyed by term handle, so it does not move `a'`.
#[test]
fn member_copy_inside_an_alias_principal_hides_no_asymmetry() {
    let fixture = principal_fixture();
    let t = fixture.t;
    let (mut builder, mut checker) = start(&fixture.snapshot);
    let premise = root(&mut builder, &mut checker, fixture.range_id, t.range_x);
    establish_truth(&mut builder, &mut checker, t.truth, ScopeId::FULL);
    let (copy, copy_step) =
        builder.fresh_term(t.sort, Operator::Apply(t.a_declaration), Box::new([]));
    accept(&mut checker, copy_step);
    let (principal, principal_step) = builder.fresh_term(
        fixture.snapshot.bool_sort(),
        Operator::Equal,
        vec![TermRef::Original(t.y), TermRef::Fresh(copy)].into_boxed_slice(),
    );
    accept(&mut checker, principal_step);
    accept(
        &mut checker,
        builder.step(CertificateRule::SatAtom {
            variable: 1,
            term: TermRef::Fresh(principal),
        }),
    );
    accept(
        &mut checker,
        builder.step(CertificateRule::SatEqualityAlias {
            left: TermRef::Original(t.y),
            right: TermRef::Original(t.a),
            literal: lit(1, true),
        }),
    );
    accept(
        &mut checker,
        builder.step(CertificateRule::SatLiteralAlias {
            term: TermRef::Original(fixture.equal_ya),
            literal: lit(1, true),
        }),
    );
    // State the redirect would read: a checked alias whose principal hides the member.
    assert_eq!(
        checker
            .sat_variables
            .get(&TermRef::Original(fixture.equal_ya)),
        Some(&lit(1, true))
    );
    assert_eq!(checker.sat_bindings[1].0, TermRef::Fresh(principal));
    assert!(checker
        .same_sat_term(TermRef::Original(t.a), TermRef::Fresh(copy))
        .unwrap());
    let step = restriction(&mut builder, &t, premise, TermRef::Original(t.equal_xa));
    let outcome = checker.submit(step);
    assert_eq!(
        outcome,
        CertificateOutcome::Rejected(CertificateError::InvalidSymmetryWitness),
        "(= y a) is not invariant; a principal redirect must not hide `a` behind its fresh copy",
    );
}

/// The term bound to a SAT variable is not always its own principal: a proxy variable is bound to
/// a term that keeps an earlier alias on a lower variable. A redirect through
/// `sat_bindings[variable].0` therefore meets chains; each hop lowers the variable index.
#[test]
fn binding_term_is_not_always_its_own_principal() {
    let fixture = fact_fixture();
    let t = fixture.t;
    let (mut builder, mut checker) = start(&fixture.snapshot);
    establish_truth(&mut builder, &mut checker, t.truth, ScopeId::FULL);
    let (copy, copy_step) =
        builder.fresh_term(t.sort, Operator::Apply(t.a_declaration), Box::new([]));
    accept(&mut checker, copy_step);
    let pred_of_copy = |builder: &mut CertificateBuilder, checker: &mut CertificateChecker<'_>| {
        let (id, step) = builder.fresh_term(
            fixture.snapshot.bool_sort(),
            Operator::Apply(t.pred),
            vec![TermRef::Fresh(copy)].into_boxed_slice(),
        );
        accept(checker, step);
        TermRef::Fresh(id)
    };
    let first = pred_of_copy(&mut builder, &mut checker);
    let second = pred_of_copy(&mut builder, &mut checker);
    let pred_a = TermRef::Original(fixture.pred_a);
    // Variable 1 is bound to the first fresh `(P a')`; the original `(P a)` is aliased to it.
    accept(
        &mut checker,
        builder.step(CertificateRule::SatAtom {
            variable: 1,
            term: first,
        }),
    );
    accept(
        &mut checker,
        builder.step(CertificateRule::SatLiteralAlias {
            term: pred_a,
            literal: lit(1, true),
        }),
    );
    // Variable 2 is then bound to `(P a)` itself (the proxy shape); its alias stays on variable 1.
    accept(
        &mut checker,
        builder.step(CertificateRule::SatAtom {
            variable: 2,
            term: pred_a,
        }),
    );
    accept(
        &mut checker,
        builder.step(CertificateRule::SatLiteralAlias {
            term: second,
            literal: lit(2, true),
        }),
    );
    assert_eq!(checker.sat_variables.get(&second), Some(&lit(2, true)));
    assert_eq!(checker.sat_bindings[2].0, pred_a);
    assert_eq!(
        checker.sat_variables.get(&pred_a),
        Some(&lit(1, true)),
        "the term bound to variable 2 has its own alias on variable 1",
    );
    assert_eq!(checker.sat_bindings[1].0, first);
    assert_eq!(checker.sat_variables.get(&first), Some(&lit(1, true)));
}

/// The only assertion is the NEGATED range `(not (or (= x a) (= x b) (= x c)))`, aliased (validly)
/// to the negative literal of the bound range. A redirect that hands the principal's structure to
/// `validate_range` without the sign would accept `(= x a)` as a restriction of a satisfiable set
/// that then becomes unsatisfiable.
#[test]
fn negated_alias_on_a_range_root_keeps_its_sign() {
    let mut session = Session::new();
    let t = base(&mut session);
    let negated_range = session.construct(Operator::Not, &[t.range_x]).unwrap();
    let negated_id = session.assert(negated_range, None).unwrap();
    let mention = session
        .construct(Operator::Or, &[t.truth, t.not_true])
        .unwrap();
    session.assert(mention, None).unwrap();
    let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
    let (mut builder, mut checker) = start(&snapshot);
    let premise = root(&mut builder, &mut checker, negated_id, negated_range);
    establish_truth(&mut builder, &mut checker, t.truth, ScopeId::FULL);
    accept(
        &mut checker,
        builder.step(CertificateRule::SatAtom {
            variable: 1,
            term: TermRef::Original(t.range_x),
        }),
    );
    accept(
        &mut checker,
        builder.step(CertificateRule::SatLiteralAlias {
            term: TermRef::Original(negated_range),
            literal: lit(1, false),
        }),
    );
    let step = restriction(&mut builder, &t, premise, TermRef::Original(t.equal_xa));
    let outcome = checker.submit(step);
    assert_eq!(
        outcome,
        CertificateOutcome::Rejected(CertificateError::InvalidSymmetryWitness)
    );
}

/// The restriction clause atom is the fresh term `(not (= x a))`, aliased (validly) to the negative
/// literal of the bound `(= x a)`. The exact-clause check must keep seeing the atom's own spelling.
#[test]
fn negated_alias_on_a_restriction_clause_atom_keeps_its_sign() {
    let mut session = Session::new();
    let t = base(&mut session);
    let range_id = session.assert(t.range_x, None).unwrap();
    let mention = session
        .construct(Operator::Or, &[t.truth, t.not_true])
        .unwrap();
    session.assert(mention, None).unwrap();
    let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
    let (mut builder, mut checker) = start(&snapshot);
    let premise = root(&mut builder, &mut checker, range_id, t.range_x);
    establish_truth(&mut builder, &mut checker, t.truth, ScopeId::FULL);
    accept(
        &mut checker,
        builder.step(CertificateRule::SatAtom {
            variable: 1,
            term: TermRef::Original(t.equal_xa),
        }),
    );
    let (negated, negated_step) = builder.fresh_term(
        snapshot.bool_sort(),
        Operator::Not,
        vec![TermRef::Original(t.equal_xa)].into_boxed_slice(),
    );
    accept(&mut checker, negated_step);
    accept(
        &mut checker,
        builder.step(CertificateRule::SatLiteralAlias {
            term: TermRef::Fresh(negated),
            literal: lit(1, false),
        }),
    );
    let step = restriction(&mut builder, &t, premise, TermRef::Fresh(negated));
    let outcome = checker.submit(step);
    assert_eq!(
        outcome,
        CertificateOutcome::Rejected(CertificateError::InvalidSymmetryWitness)
    );
}
