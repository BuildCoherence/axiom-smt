use std::collections::{BTreeSet, HashSet};
use std::fs;
use std::path::Path;

use super::lrat::RupWork;
use super::*;
use crate::query::{CheckLimits, QuerySnapshot};
use crate::session::{AssertionId, Session};
use crate::term::{Operator, Term};

#[derive(Clone, Copy)]
struct Terms {
    equal_ab: Term,
    equal_fa_fb: Term,
    not_equal_fa_fb: Term,
    p: Term,
    q: Term,
    not_q: Term,
    equality_assertion: AssertionId,
    disequality_assertion: AssertionId,
    p_assertion: AssertionId,
    q_assertion: AssertionId,
}

fn fixture() -> (Session, QuerySnapshot, Terms) {
    let mut session = Session::new();
    let sort = session.declare_sort("U").unwrap();
    let a_declaration = session.declare("a", &[], sort).unwrap();
    let b_declaration = session.declare("b", &[], sort).unwrap();
    let f_declaration = session.declare("f", &[sort], sort).unwrap();
    let p_declaration = session.declare("p", &[], session.bool_sort()).unwrap();
    let q_declaration = session.declare("q", &[], session.bool_sort()).unwrap();
    let a = session.apply(a_declaration, &[]).unwrap();
    let b = session.apply(b_declaration, &[]).unwrap();
    let fa = session.apply(f_declaration, &[a]).unwrap();
    let fb = session.apply(f_declaration, &[b]).unwrap();
    let p = session.apply(p_declaration, &[]).unwrap();
    let q = session.apply(q_declaration, &[]).unwrap();
    let equal_ab = session.construct(Operator::Equal, &[a, b]).unwrap();
    let equal_fa_fb = session.construct(Operator::Equal, &[fa, fb]).unwrap();
    let not_equal_fa_fb = session.construct(Operator::Not, &[equal_fa_fb]).unwrap();
    let not_q = session.construct(Operator::Not, &[q]).unwrap();
    let equality_assertion = session.assert(equal_ab, None).unwrap();
    let disequality_assertion = session.assert(not_equal_fa_fb, None).unwrap();
    let p_assertion = session.assert(p, None).unwrap();
    let q_assertion = session.assert(q, None).unwrap();
    let snapshot = session
        .prepare_query(&[p, not_q, p], CheckLimits::default())
        .unwrap();
    (
        session,
        snapshot,
        Terms {
            equal_ab,
            equal_fa_fb,
            not_equal_fa_fb,
            p,
            q,
            not_q,
            equality_assertion,
            disequality_assertion,
            p_assertion,
            q_assertion,
        },
    )
}

#[derive(Clone, Copy)]
struct RupTerms {
    p: Term,
    q: Term,
    not_p: Term,
    not_q: Term,
    implies_pq: Term,
    p_assertion: AssertionId,
    q_assertion: AssertionId,
    not_p_assertion: AssertionId,
    not_q_assertion: AssertionId,
}

#[derive(Clone, Copy)]
struct RupHandles {
    p_root: AcceptedStepId,
    q_root: AcceptedStepId,
    not_p_root: AcceptedStepId,
    not_q_root: AcceptedStepId,
    negative_p: AcceptedStepId,
    negative_q: AcceptedStepId,
    not_definition: AcceptedStepId,
    implies_definition: AcceptedStepId,
    not_atom: FreshAtomId,
    implies_atom: FreshAtomId,
}

fn rup_fixture() -> (Session, QuerySnapshot, RupTerms) {
    let mut session = Session::new();
    let p_declaration = session.declare("rup-p", &[], session.bool_sort()).unwrap();
    let q_declaration = session.declare("rup-q", &[], session.bool_sort()).unwrap();
    let p = session.apply(p_declaration, &[]).unwrap();
    let q = session.apply(q_declaration, &[]).unwrap();
    let not_p = session.construct(Operator::Not, &[p]).unwrap();
    let not_q = session.construct(Operator::Not, &[q]).unwrap();
    let implies_pq = session.construct(Operator::Implies, &[p, q]).unwrap();
    let p_assertion = session.assert(p, None).unwrap();
    let q_assertion = session.assert(q, None).unwrap();
    let not_p_assertion = session.assert(not_p, None).unwrap();
    let not_q_assertion = session.assert(not_q, None).unwrap();
    session.assert(implies_pq, None).unwrap();
    let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
    (
        session,
        snapshot,
        RupTerms {
            p,
            q,
            not_p,
            not_q,
            implies_pq,
            p_assertion,
            q_assertion,
            not_p_assertion,
            not_q_assertion,
        },
    )
}

fn boolean_negation_lemma(
    builder: &mut CertificateBuilder,
    atom: Term,
    negated: Term,
    scope: ScopeId,
) -> CertificateStep {
    builder.theory_lemma(
        vec![
            Literal::negative(AtomRef::Term(TermRef::Original(negated))),
            Literal::negative(AtomRef::Term(TermRef::Original(atom))),
        ]
        .into_boxed_slice(),
        TheoryPayload::QfUfOrderedConflict {
            literals: vec![
                QfUfNode::Term(TermRef::Original(atom)),
                QfUfNode::Term(TermRef::Original(atom)),
            ]
            .into_boxed_slice(),
            steps: Box::new([]),
        },
        scope,
    )
}

fn negative_boolean_lemma(
    builder: &mut CertificateBuilder,
    checker: &mut CertificateChecker<'_>,
    atom: Term,
    negated: Term,
    premise: AcceptedStepId,
    scope: ScopeId,
) -> AcceptedStepId {
    let definition = accept(
        checker,
        boolean_negation_lemma(builder, atom, negated, scope),
    );
    accept(
        checker,
        builder.rup(
            vec![Literal::negative(AtomRef::Term(TermRef::Original(atom)))].into_boxed_slice(),
            vec![accepted_clause(premise, 0), accepted_clause(definition, 0)].into_boxed_slice(),
            scope,
        ),
    )
}

fn rup_prefix<'a>(
    snapshot: &'a QuerySnapshot,
    terms: RupTerms,
    requested: UnsatEvidenceLevel,
) -> (CertificateBuilder, CertificateChecker<'a>, RupHandles) {
    let (mut builder, mut checker) = start(snapshot, requested);
    let mut root = |occurrence, term| {
        accept(
            &mut checker,
            builder.step(CertificateRule::OriginalRoot {
                occurrence,
                term: TermRef::Original(term),
            }),
        )
    };
    let p_root = root(InputOccurrence::Assertion(terms.p_assertion), terms.p);
    let q_root = root(InputOccurrence::Assertion(terms.q_assertion), terms.q);
    let not_p_root = root(
        InputOccurrence::Assertion(terms.not_p_assertion),
        terms.not_p,
    );
    let not_q_root = root(
        InputOccurrence::Assertion(terms.not_q_assertion),
        terms.not_q,
    );
    let negative_p = negative_boolean_lemma(
        &mut builder,
        &mut checker,
        terms.p,
        terms.not_p,
        not_p_root,
        ScopeId::FULL,
    );
    let negative_q = negative_boolean_lemma(
        &mut builder,
        &mut checker,
        terms.q,
        terms.not_q,
        not_q_root,
        ScopeId::FULL,
    );
    let (not_atom, not_step) = builder.definitional_cnf_with(
        TermRef::Original(terms.not_p),
        DefinitionDirection::Both,
        ScopeId::FULL,
        |defined| not_definition(defined, terms.p),
    );
    let not_definition = accept(&mut checker, not_step);
    let (implies_atom, implies_step) = builder.definitional_cnf_with(
        TermRef::Original(terms.implies_pq),
        DefinitionDirection::Forward,
        ScopeId::FULL,
        |defined| {
            vec![vec![
                Literal::negative(AtomRef::Fresh(defined)),
                Literal::negative(AtomRef::Term(TermRef::Original(terms.p))),
                Literal::positive(AtomRef::Term(TermRef::Original(terms.q))),
            ]
            .into_boxed_slice()]
            .into_boxed_slice()
        },
    );
    let implies_definition = accept(&mut checker, implies_step);
    (
        builder,
        checker,
        RupHandles {
            p_root,
            q_root,
            not_p_root,
            not_q_root,
            negative_p,
            negative_q,
            not_definition,
            implies_definition,
            not_atom,
            implies_atom,
        },
    )
}

fn accepted_clause(premise: AcceptedStepId, index: u32) -> AcceptedClauseId {
    AcceptedClauseId::new(premise, index)
}

fn accept_all_roots(
    snapshot: &QuerySnapshot,
    builder: &mut CertificateBuilder,
    checker: &mut CertificateChecker<'_>,
) -> Vec<AcceptedStepId> {
    let mut roots = Vec::new();
    for assertion in snapshot.assertions() {
        roots.push(accept(
            checker,
            builder.step(CertificateRule::OriginalRoot {
                occurrence: InputOccurrence::Assertion(assertion.id),
                term: TermRef::Original(assertion.term),
            }),
        ));
    }
    for (ordinal, assumption) in snapshot.assumptions().iter().enumerate() {
        roots.push(accept(
            checker,
            builder.step(CertificateRule::OriginalRoot {
                occurrence: InputOccurrence::Assumption(
                    u32::try_from(ordinal).expect("bounded fixture assumption ordinal"),
                ),
                term: TermRef::Original(assumption.term),
            }),
        ));
    }
    roots
}

fn start(
    snapshot: &QuerySnapshot,
    requested: UnsatEvidenceLevel,
) -> (CertificateBuilder, CertificateChecker<'_>) {
    let builder = CertificateBuilder::new(snapshot).unwrap();
    let checker = CertificateChecker::new(snapshot, builder.binding().clone(), requested).unwrap();
    (builder, checker)
}

fn accept(checker: &mut CertificateChecker<'_>, step: CertificateStep) -> AcceptedStepId {
    match checker.submit(step) {
        CertificateOutcome::Accepted(handle) => handle,
        outcome => panic!("expected accepted certificate step, got {outcome:?}"),
    }
}

pub(super) fn default_encoding_prefix<'a>(
    snapshot: &'a QuerySnapshot,
    atoms: &[Term],
) -> (CertificateBuilder, CertificateChecker<'a>) {
    let (mut builder, mut checker) = start(snapshot, UnsatEvidenceLevel::Full);
    let (truth, step) = builder.fresh_term(
        snapshot.bool_sort(),
        Operator::BoolConst(true),
        Box::new([]),
    );
    accept(&mut checker, step);
    accept(
        &mut checker,
        builder.step(CertificateRule::SatAtom {
            variable: 0,
            term: TermRef::Fresh(truth),
        }),
    );
    accept(
        &mut checker,
        builder.step(CertificateRule::SatDefinition {
            variable: 0,
            term: TermRef::Fresh(truth),
            direction: DefinitionDirection::Both,
            auxiliaries: Box::new([]),
            clauses: vec![vec![SatLiteral {
                variable: 0,
                positive: true,
            }]
            .into_boxed_slice()]
            .into_boxed_slice(),
            scope: ScopeId::FULL,
        }),
    );
    for (index, &atom) in atoms.iter().enumerate() {
        accept(
            &mut checker,
            builder.step(CertificateRule::SatAtom {
                variable: index as u32 + 1,
                term: TermRef::Original(atom),
            }),
        );
    }
    (builder, checker)
}

fn default_encoding_gate(
    builder: &mut CertificateBuilder,
    checker: &mut CertificateChecker<'_>,
    snapshot: &QuerySnapshot,
    variable: u32,
    operator: Operator,
    arguments: Vec<TermRef>,
) -> TermRef {
    let (id, step) =
        builder.fresh_term(snapshot.bool_sort(), operator, arguments.into_boxed_slice());
    accept(checker, step);
    let term = TermRef::Fresh(id);
    accept(
        checker,
        builder.step(CertificateRule::SatAtom { variable, term }),
    );
    term
}

fn default_encoding_negation(
    builder: &mut CertificateBuilder,
    checker: &mut CertificateChecker<'_>,
    snapshot: &QuerySnapshot,
    argument: TermRef,
    variable: u32,
) -> TermRef {
    let (id, step) = builder.fresh_term(
        snapshot.bool_sort(),
        Operator::Not,
        vec![argument].into_boxed_slice(),
    );
    accept(checker, step);
    let term = TermRef::Fresh(id);
    accept(
        checker,
        builder.step(CertificateRule::SatLiteralAlias {
            term,
            literal: SatLiteral {
                variable,
                positive: false,
            },
        }),
    );
    term
}

fn default_encoding_equality_atom(
    builder: &mut CertificateBuilder,
    checker: &mut CertificateChecker<'_>,
    snapshot: &QuerySnapshot,
    variable: u32,
    left: Term,
    right: Term,
) -> TermRef {
    let term = default_encoding_gate(
        builder,
        checker,
        snapshot,
        variable,
        Operator::Equal,
        vec![TermRef::Original(left), TermRef::Original(right)],
    );
    accept(
        checker,
        builder.step(CertificateRule::SatEqualityAtom {
            variable,
            left: TermRef::Original(left),
            right: TermRef::Original(right),
        }),
    );
    term
}

#[test]
fn default_encoding_and_gate_requires_exact_clause_lengths() {
    for mutation in 0..3 {
        let lit = |variable, positive| SatLiteral { variable, positive };
        let mut session = Session::new();
        let mut atoms = Vec::new();
        for name in ["default-length-p", "default-length-q"] {
            let declaration = session.declare(name, &[], session.bool_sort()).unwrap();
            atoms.push(session.apply(declaration, &[]).unwrap());
        }
        let root = session
            .construct(Operator::And, &[atoms[0], atoms[1]])
            .unwrap();
        session.assert(root, None).unwrap();
        for &atom in &atoms {
            session.assert(atom, None).unwrap();
        }
        let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
        let (mut builder, mut checker) = default_encoding_prefix(&snapshot, &atoms);
        let gate = default_encoding_gate(
            &mut builder,
            &mut checker,
            &snapshot,
            3,
            Operator::And,
            vec![TermRef::Original(atoms[0]), TermRef::Original(atoms[1])],
        );
        let mut clauses = vec![
            vec![lit(3, false), lit(1, true)],
            vec![lit(3, false), lit(2, true)],
            vec![lit(3, true), lit(1, false), lit(2, false)],
        ];
        match mutation {
            1 => {
                clauses[0].pop();
            }
            2 => {
                clauses[2].pop();
            }
            _ => {}
        }
        let outcome = checker.submit(builder.step(CertificateRule::SatDefaultEncoding {
            term: TermRef::Original(root),
            literal: lit(3, true),
            direction: DefinitionDirection::Both,
            auxiliaries: vec![(3, gate)].into_boxed_slice(),
            clauses: clauses.into_iter().map(Vec::into_boxed_slice).collect(),
            scope: ScopeId::FULL,
        }));
        assert_eq!(
            matches!(outcome, CertificateOutcome::Accepted(_)),
            mutation == 0,
            "mutation {mutation}: {outcome:?}"
        );
    }
}

#[test]
fn default_encoding_ternary_uninterpreted_distinct_requires_all_pairs() {
    for mutation in 0..3 {
        let lit = |variable, positive| SatLiteral { variable, positive };
        let mut session = Session::new();
        let sort = session.declare_sort("default-distinct-U").unwrap();
        let mut atoms = Vec::new();
        for name in ["default-a", "default-b", "default-c"] {
            let declaration = session.declare(name, &[], sort).unwrap();
            atoms.push(session.apply(declaration, &[]).unwrap());
        }
        let root = session.construct(Operator::Distinct, &atoms).unwrap();
        session.assert(root, None).unwrap();
        let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
        let (mut builder, mut checker) = default_encoding_prefix(&snapshot, &[]);
        let (a, b, c) = (atoms[0], atoms[1], atoms[2]);
        let e_ab = default_encoding_equality_atom(&mut builder, &mut checker, &snapshot, 1, a, b);
        let e_bc = default_encoding_equality_atom(&mut builder, &mut checker, &snapshot, 2, b, c);
        let e_ac = default_encoding_equality_atom(&mut builder, &mut checker, &snapshot, 3, a, c);
        let n_ab = default_encoding_negation(&mut builder, &mut checker, &snapshot, e_ab, 1);
        let n_bc = default_encoding_negation(&mut builder, &mut checker, &snapshot, e_bc, 2);
        let n_ac = default_encoding_negation(&mut builder, &mut checker, &snapshot, e_ac, 3);
        let all = default_encoding_gate(
            &mut builder,
            &mut checker,
            &snapshot,
            4,
            Operator::And,
            vec![n_ab, n_bc, n_ac],
        );
        let adjacent = default_encoding_gate(
            &mut builder,
            &mut checker,
            &snapshot,
            5,
            Operator::And,
            vec![n_ab, n_bc],
        );
        let (literal, auxiliaries, clauses) = match mutation {
            0 => (
                lit(4, true),
                vec![(4, all)],
                vec![
                    vec![lit(4, false), lit(1, false)],
                    vec![lit(4, false), lit(2, false)],
                    vec![lit(4, false), lit(3, false)],
                    vec![lit(4, true), lit(1, true), lit(2, true), lit(3, true)],
                ],
            ),
            1 => (
                lit(5, true),
                vec![(5, adjacent)],
                vec![
                    vec![lit(5, false), lit(1, false)],
                    vec![lit(5, false), lit(2, false)],
                    vec![lit(5, true), lit(1, true), lit(2, true)],
                ],
            ),
            _ => (lit(1, false), vec![], vec![]),
        };
        let outcome = checker.submit(builder.step(CertificateRule::SatDefaultEncoding {
            term: TermRef::Original(root),
            literal,
            direction: DefinitionDirection::Both,
            auxiliaries: auxiliaries.into_boxed_slice(),
            clauses: clauses.into_iter().map(Vec::into_boxed_slice).collect(),
            scope: ScopeId::FULL,
        }));
        assert_eq!(
            matches!(outcome, CertificateOutcome::Accepted(_)),
            mutation == 0,
            "mutation {mutation}: {outcome:?}"
        );
    }
}

#[test]
fn sat_equality_alias_requires_binary_matching_sides() {
    for mutation in 0..7 {
        let lit = |variable, positive| SatLiteral { variable, positive };
        let mut session = Session::new();
        let sort = session.declare_sort("default-distinct-U").unwrap();
        let mut atoms = Vec::new();
        for name in ["default-a", "default-b", "default-c"] {
            let declaration = session.declare(name, &[], sort).unwrap();
            atoms.push(session.apply(declaration, &[]).unwrap());
        }
        let (a, b, c) = (atoms[0], atoms[1], atoms[2]);
        let binary = session.construct(Operator::Equal, &[a, b]).unwrap();
        let ternary = session.construct(Operator::Distinct, &atoms).unwrap();
        session.assert(binary, None).unwrap();
        session.assert(ternary, None).unwrap();
        let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
        let (mut builder, mut checker) = default_encoding_prefix(&snapshot, &[]);
        let [ta, tb, tc] = [a, b, c].map(TermRef::Original);
        default_encoding_gate(
            &mut builder,
            &mut checker,
            &snapshot,
            1,
            Operator::Equal,
            vec![ta, tb],
        );
        default_encoding_gate(
            &mut builder,
            &mut checker,
            &snapshot,
            2,
            Operator::Distinct,
            vec![ta, tb, tc],
        );
        let (left, right, literal, accepted) = match mutation {
            0 => (ta, tb, lit(1, true), true),
            1 => (tb, ta, lit(1, true), true),
            2 => (ta, tc, lit(1, true), false),
            3 => (tc, tb, lit(1, true), false),
            4 => (ta, tb, lit(1, false), false),
            5 => (ta, tb, lit(2, true), false),
            _ => (ta, ta, lit(1, true), false),
        };
        let outcome = checker.submit(builder.step(CertificateRule::SatEqualityAlias {
            left,
            right,
            literal,
        }));
        assert_eq!(
            matches!(outcome, CertificateOutcome::Accepted(_)),
            accepted,
            "mutation {mutation}: {outcome:?}"
        );
    }
}

#[test]
fn default_encoding_signed_gates_check_exact_emissions() {
    for operator in [
        Operator::And,
        Operator::Or,
        Operator::Xor,
        Operator::Equal,
        Operator::Ite,
    ] {
        for mutation in 0..9 {
            let mut session = Session::new();
            let mut atoms = Vec::new();
            for name in ["default-p", "default-q", "default-r"] {
                let declaration = session.declare(name, &[], session.bool_sort()).unwrap();
                atoms.push(session.apply(declaration, &[]).unwrap());
            }
            let arguments = if operator == Operator::Ite {
                atoms.clone()
            } else {
                atoms[..2].to_vec()
            };
            let root = session.construct(operator, &arguments).unwrap();
            session.assert(root, None).unwrap();
            for &atom in &atoms {
                session.assert(atom, None).unwrap();
            }
            let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
            let (mut builder, mut checker) = default_encoding_prefix(&snapshot, &atoms);
            let mut gate_args = arguments
                .iter()
                .copied()
                .map(TermRef::Original)
                .collect::<Vec<_>>();
            if operator == Operator::Or {
                for (index, arg) in gate_args.iter_mut().enumerate() {
                    let (id, step) = builder.fresh_term(
                        snapshot.bool_sort(),
                        Operator::Not,
                        vec![*arg].into_boxed_slice(),
                    );
                    accept(&mut checker, step);
                    *arg = TermRef::Fresh(id);
                    accept(
                        &mut checker,
                        builder.step(CertificateRule::SatLiteralAlias {
                            term: *arg,
                            literal: SatLiteral {
                                variable: index as u32 + 1,
                                positive: false,
                            },
                        }),
                    );
                }
            }
            if mutation == 5 {
                gate_args.swap(0, 1);
            }
            let gate_operator = match operator {
                Operator::Or => Operator::And,
                Operator::Equal => Operator::Xor,
                operator => operator,
            };
            let gate = default_encoding_gate(
                &mut builder,
                &mut checker,
                &snapshot,
                4,
                gate_operator,
                gate_args,
            );
            let lit = |variable, positive| SatLiteral { variable, positive };
            let mut clauses: Vec<Vec<SatLiteral>> = match operator {
                Operator::And => vec![
                    vec![lit(4, false), lit(1, true)],
                    vec![lit(4, false), lit(2, true)],
                    vec![lit(4, true), lit(1, false), lit(2, false)],
                ],
                Operator::Or => vec![
                    vec![lit(4, false), lit(1, false)],
                    vec![lit(4, false), lit(2, false)],
                    vec![lit(4, true), lit(1, true), lit(2, true)],
                ],
                Operator::Xor | Operator::Equal => vec![
                    vec![lit(4, false), lit(1, true), lit(2, true)],
                    vec![lit(4, false), lit(1, false), lit(2, false)],
                    vec![lit(4, true), lit(1, false), lit(2, true)],
                    vec![lit(4, true), lit(1, true), lit(2, false)],
                ],
                Operator::Ite => vec![
                    vec![lit(4, false), lit(1, false), lit(2, true)],
                    vec![lit(4, false), lit(1, true), lit(3, true)],
                    vec![lit(4, true), lit(1, false), lit(2, false)],
                    vec![lit(4, true), lit(1, true), lit(3, false)],
                ],
                _ => unreachable!(),
            };
            let mut literal = lit(4, !matches!(operator, Operator::Or | Operator::Equal));
            let mut auxiliaries = vec![(4, gate)];
            match mutation {
                1 => literal.positive = !literal.positive,
                2 => clauses[0][1].positive = !clauses[0][1].positive,
                3 => {
                    clauses.pop();
                }
                4 => clauses.push(clauses[0].clone()),
                6 => auxiliaries.push((4, gate)),
                8 => auxiliaries[0].0 = 3,
                _ => {}
            }
            let outcome = checker.submit(builder.step(CertificateRule::SatDefaultEncoding {
                term: TermRef::Original(root),
                literal,
                direction: DefinitionDirection::Both,
                auxiliaries: auxiliaries.into_boxed_slice(),
                clauses: clauses.into_iter().map(Vec::into_boxed_slice).collect(),
                scope: if mutation == 7 {
                    ScopeId::from_raw(99)
                } else {
                    ScopeId::FULL
                },
            }));
            assert_eq!(
                matches!(outcome, CertificateOutcome::Accepted(_)),
                mutation == 0,
                "operator {operator:?}, mutation {mutation}: {outcome:?}"
            );
        }
    }
}

#[test]
fn default_encoding_folds_constants_duplicates_and_complements() {
    for case in 0..9 {
        let mut session = Session::new();
        let declaration = session
            .declare("default-fold-p", &[], session.bool_sort())
            .unwrap();
        let p = session.apply(declaration, &[]).unwrap();
        let truth = session.bool_const(true).unwrap();
        let falsity = session.bool_const(false).unwrap();
        let not_p = session.construct(Operator::Not, &[p]).unwrap();
        let (operator, args, variable, positive) = match case {
            0 => (Operator::And, vec![p, p], 1, true),
            1 => (Operator::And, vec![p, truth], 1, true),
            2 => (Operator::And, vec![p, falsity], 0, false),
            3 => (Operator::And, vec![p, not_p], 0, false),
            4 => (Operator::Or, vec![p, not_p], 0, true),
            5 => (Operator::Xor, vec![p, truth], 1, false),
            6 => (Operator::Xor, vec![p, not_p], 0, true),
            7 => (Operator::Ite, vec![truth, p, not_p], 1, true),
            _ => (Operator::Ite, vec![p, not_p, not_p], 1, false),
        };
        let root = session.construct(operator, &args).unwrap();
        session.assert(root, None).unwrap();
        for term in [truth, falsity, not_p] {
            session.assert(term, None).unwrap();
        }
        let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
        for mutation in 0..3 {
            let (mut builder, mut checker) = default_encoding_prefix(&snapshot, &[p]);
            for (term, variable, positive) in
                [(truth, 0, true), (falsity, 0, false), (not_p, 1, false)]
            {
                accept(
                    &mut checker,
                    builder.step(CertificateRule::SatDefaultEncoding {
                        term: TermRef::Original(term),
                        literal: SatLiteral { variable, positive },
                        direction: DefinitionDirection::Both,
                        auxiliaries: Box::new([]),
                        clauses: Box::new([]),
                        scope: ScopeId::FULL,
                    }),
                );
            }
            let outcome = checker.submit(builder.step(CertificateRule::SatDefaultEncoding {
                term: TermRef::Original(root),
                literal: SatLiteral {
                    variable,
                    positive: if mutation == 1 { !positive } else { positive },
                },
                direction: DefinitionDirection::Both,
                auxiliaries: Box::new([]),
                clauses: if mutation == 2 {
                    vec![Vec::<SatLiteral>::new().into_boxed_slice()].into_boxed_slice()
                } else {
                    Box::new([])
                },
                scope: ScopeId::FULL,
            }));
            assert_eq!(
                matches!(outcome, CertificateOutcome::Accepted(_)),
                mutation == 0,
                "case {case}, mutation {mutation}: {outcome:?}"
            );
        }
    }
}

#[test]
fn default_encoding_preserves_negative_source_obligations() {
    let mut session = Session::new();
    let pd = session
        .declare("default-polarity-p", &[], session.bool_sort())
        .unwrap();
    let qd = session
        .declare("default-polarity-q", &[], session.bool_sort())
        .unwrap();
    let p = session.apply(pd, &[]).unwrap();
    let q = session.apply(qd, &[]).unwrap();
    let conjunction = session.construct(Operator::And, &[p, q]).unwrap();
    let hd = session
        .declare(
            "default-polarity-h",
            &[session.bool_sort()],
            session.bool_sort(),
        )
        .unwrap();
    let observed = session.apply(hd, &[conjunction]).unwrap();
    let negative = session.construct(Operator::Not, &[observed]).unwrap();
    session.assert(negative, None).unwrap();
    let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
    let (mut builder, mut checker) = default_encoding_prefix(&snapshot, &[p, q]);
    let gate = default_encoding_gate(
        &mut builder,
        &mut checker,
        &snapshot,
        3,
        Operator::And,
        vec![TermRef::Original(p), TermRef::Original(q)],
    );
    let outcome = checker.submit(
        builder.step(CertificateRule::SatDefaultEncoding {
            term: TermRef::Original(conjunction),
            literal: SatLiteral {
                variable: 3,
                positive: true,
            },
            direction: DefinitionDirection::Forward,
            auxiliaries: vec![(3, gate)].into_boxed_slice(),
            clauses: vec![
                vec![
                    SatLiteral {
                        variable: 3,
                        positive: false,
                    },
                    SatLiteral {
                        variable: 1,
                        positive: true,
                    },
                ]
                .into_boxed_slice(),
                vec![
                    SatLiteral {
                        variable: 3,
                        positive: false,
                    },
                    SatLiteral {
                        variable: 2,
                        positive: true,
                    },
                ]
                .into_boxed_slice(),
            ]
            .into_boxed_slice(),
            scope: ScopeId::FULL,
        }),
    );
    assert_eq!(
        outcome,
        CertificateOutcome::Rejected(CertificateError::InvalidDefinition)
    );
}

#[test]
fn default_reflexive_equality_requires_identical_terms_and_checked_truth() {
    let mut session = Session::new();
    let sort = session.declare_sort("default-reflexive-U").unwrap();
    let ad = session.declare("default-reflexive-a", &[], sort).unwrap();
    let bd = session.declare("default-reflexive-b", &[], sort).unwrap();
    let a = session.apply(ad, &[]).unwrap();
    let b = session.apply(bd, &[]).unwrap();
    let root = session.construct(Operator::Equal, &[a, b]).unwrap();
    session.assert(root, None).unwrap();
    let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
    for mutation in 0..4 {
        let (mut builder, mut checker) = if mutation == 3 {
            start(&snapshot, UnsatEvidenceLevel::Full)
        } else {
            default_encoding_prefix(&snapshot, &[])
        };
        let outcome = checker.submit(builder.step(CertificateRule::SatReflexiveEquality {
            left: TermRef::Original(a),
            right: TermRef::Original(if mutation == 1 { b } else { a }),
            literal: SatLiteral {
                variable: 0,
                positive: mutation != 2,
            },
        }));
        assert_eq!(
            matches!(outcome, CertificateOutcome::Accepted(_)),
            mutation == 0,
            "{outcome:?}"
        );
    }
}

#[test]
fn default_encoding_congruence_aliases_check_boolean_values_and_ite_folds() {
    let mut session = Session::new();
    let sort = session.declare_sort("default-congruence-U").unwrap();
    let bool_sort = session.bool_sort();
    let pd = session
        .declare("default-congruence-p", &[], bool_sort)
        .unwrap();
    let qd = session
        .declare("default-congruence-q", &[], bool_sort)
        .unwrap();
    let ad = session.declare("default-congruence-a", &[], sort).unwrap();
    let fd = session
        .declare("default-congruence-f", &[bool_sort], sort)
        .unwrap();
    let gd = session
        .declare("default-congruence-g", &[bool_sort], bool_sort)
        .unwrap();
    let p = session.apply(pd, &[]).unwrap();
    let q = session.apply(qd, &[]).unwrap();
    let a = session.apply(ad, &[]).unwrap();
    let truth = session.bool_const(true).unwrap();
    let equal_truth_p = session.construct(Operator::Equal, &[truth, p]).unwrap();
    let fp = session.apply(fd, &[p]).unwrap();
    let fq = session.apply(fd, &[q]).unwrap();
    let fequal = session.apply(fd, &[equal_truth_p]).unwrap();
    let gp = session.apply(gd, &[p]).unwrap();
    let gq = session.apply(gd, &[q]).unwrap();
    let gequal = session.apply(gd, &[equal_truth_p]).unwrap();
    let term_ite = session.construct(Operator::Ite, &[truth, fp, a]).unwrap();
    for term in [gp, gq, gequal] {
        session.assert(term, None).unwrap();
    }
    for sides in [[fp, a], [fq, fequal], [term_ite, fp]] {
        let equality = session.construct(Operator::Equal, &sides).unwrap();
        session.assert(equality, None).unwrap();
    }
    let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
    for mutation in 0..5 {
        let (mut builder, mut checker) = default_encoding_prefix(&snapshot, &[p, q]);
        for (term, variable) in [(truth, 0), (equal_truth_p, 1)] {
            accept(
                &mut checker,
                builder.step(CertificateRule::SatDefaultEncoding {
                    term: TermRef::Original(term),
                    literal: SatLiteral {
                        variable,
                        positive: true,
                    },
                    direction: DefinitionDirection::Both,
                    auxiliaries: Box::new([]),
                    clauses: Box::new([]),
                    scope: ScopeId::FULL,
                }),
            );
        }
        accept(
            &mut checker,
            builder.step(CertificateRule::SatAtom {
                variable: 3,
                term: TermRef::Original(gp),
            }),
        );
        if mutation <= 2 {
            let outcome = checker.submit(builder.step(CertificateRule::SatLiteralAlias {
                term: TermRef::Original(if mutation == 1 { gq } else { gequal }),
                literal: SatLiteral {
                    variable: 3,
                    positive: mutation != 2,
                },
            }));
            assert_eq!(
                matches!(outcome, CertificateOutcome::Accepted(_)),
                mutation == 0,
                "{outcome:?}"
            );
        } else {
            accept(
                &mut checker,
                builder.step(CertificateRule::SatReflexiveEquality {
                    left: TermRef::Original(term_ite),
                    right: TermRef::Original(fequal),
                    literal: SatLiteral {
                        variable: 0,
                        positive: true,
                    },
                }),
            );
            let gate = default_encoding_gate(
                &mut builder,
                &mut checker,
                &snapshot,
                4,
                Operator::Equal,
                vec![TermRef::Original(fp), TermRef::Original(a)],
            );
            accept(
                &mut checker,
                builder.step(CertificateRule::SatEqualityAtom {
                    variable: 4,
                    left: TermRef::Original(fp),
                    right: TermRef::Original(a),
                }),
            );
            let outcome = checker.submit(builder.step(CertificateRule::SatEqualityAlias {
                left: TermRef::Original(if mutation == 4 { fq } else { fequal }),
                right: TermRef::Original(a),
                literal: SatLiteral {
                    variable: 4,
                    positive: true,
                },
            }));
            assert_eq!(
                matches!(outcome, CertificateOutcome::Accepted(_)),
                mutation == 3,
                "gate {gate:?}: {outcome:?}"
            );
        }
    }
}

#[test]
fn default_encoding_deep_congruence_uses_bounded_stack() {
    let mut session = Session::new();
    let sort = session.declare_sort("default-deep-U").unwrap();
    let bool_sort = session.bool_sort();
    let pd = session.declare("default-deep-p", &[], bool_sort).unwrap();
    let qd = session.declare("default-deep-q", &[], bool_sort).unwrap();
    let fd = session
        .declare("default-deep-f", &[bool_sort], sort)
        .unwrap();
    let gd = session.declare("default-deep-g", &[sort], sort).unwrap();
    let p = session.apply(pd, &[]).unwrap();
    let q = session.apply(qd, &[]).unwrap();
    let truth = session.bool_const(true).unwrap();
    let alias = session.construct(Operator::Equal, &[truth, p]).unwrap();
    let mut left = session.apply(fd, &[p]).unwrap();
    let mut right = session.apply(fd, &[alias]).unwrap();
    let mut different = session.apply(fd, &[q]).unwrap();
    for _ in 0..10_000 {
        left = session.apply(gd, &[left]).unwrap();
        right = session.apply(gd, &[right]).unwrap();
        different = session.apply(gd, &[different]).unwrap();
    }
    let equality = session.construct(Operator::Equal, &[left, right]).unwrap();
    let negative = session.construct(Operator::Not, &[equality]).unwrap();
    session.assert(negative, None).unwrap();
    let different_equality = session
        .construct(Operator::Equal, &[left, different])
        .unwrap();
    session.assert(different_equality, None).unwrap();
    let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
    let (mut builder, mut checker) = default_encoding_prefix(&snapshot, &[p, q]);
    for (term, variable) in [(truth, 0), (alias, 1)] {
        accept(
            &mut checker,
            builder.step(CertificateRule::SatDefaultEncoding {
                term: TermRef::Original(term),
                literal: SatLiteral {
                    variable,
                    positive: true,
                },
                direction: DefinitionDirection::Both,
                auxiliaries: Box::new([]),
                clauses: Box::new([]),
                scope: ScopeId::FULL,
            }),
        );
    }
    accept(
        &mut checker,
        builder.step(CertificateRule::SatReflexiveEquality {
            left: TermRef::Original(left),
            right: TermRef::Original(right),
            literal: SatLiteral {
                variable: 0,
                positive: true,
            },
        }),
    );
    let outcome = checker.submit(builder.step(CertificateRule::SatReflexiveEquality {
        left: TermRef::Original(left),
        right: TermRef::Original(different),
        literal: SatLiteral {
            variable: 0,
            positive: true,
        },
    }));
    assert_eq!(
        outcome,
        CertificateOutcome::Rejected(CertificateError::InvalidDefinition)
    );
}

#[test]
fn default_encoding_congruence_cache_rejects_deleted_descendants() {
    let mut session = Session::new();
    let sort = session.declare_sort("default-deleted-U").unwrap();
    let bool_sort = session.bool_sort();
    let pd = session
        .declare("default-deleted-p", &[], bool_sort)
        .unwrap();
    let fd = session
        .declare("default-deleted-f", &[bool_sort], sort)
        .unwrap();
    let p = session.apply(pd, &[]).unwrap();
    let fp = session.apply(fd, &[p]).unwrap();
    let root = session.construct(Operator::Equal, &[fp, fp]).unwrap();
    session.assert(root, None).unwrap();
    let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
    let (mut builder, mut checker) = default_encoding_prefix(&snapshot, &[p]);
    let mut argument = TermRef::Original(p);
    let mut alias_declarations = Vec::new();
    for positive in [false, true] {
        let (id, step) =
            builder.fresh_term(bool_sort, Operator::Not, vec![argument].into_boxed_slice());
        alias_declarations.push(accept(&mut checker, step));
        argument = TermRef::Fresh(id);
        accept(
            &mut checker,
            builder.step(CertificateRule::SatLiteralAlias {
                term: argument,
                literal: SatLiteral {
                    variable: 1,
                    positive,
                },
            }),
        );
    }
    let (id, step) =
        builder.fresh_term(sort, Operator::Apply(fd), vec![argument].into_boxed_slice());
    accept(&mut checker, step);
    let fresh_fp = TermRef::Fresh(id);
    accept(
        &mut checker,
        builder.step(CertificateRule::SatReflexiveEquality {
            left: TermRef::Original(fp),
            right: fresh_fp,
            literal: SatLiteral {
                variable: 0,
                positive: true,
            },
        }),
    );
    accept(
        &mut checker,
        builder.step(CertificateRule::Delete {
            steps: vec![alias_declarations[1]].into_boxed_slice(),
        }),
    );
    let outcome = checker.submit(builder.step(CertificateRule::SatReflexiveEquality {
        left: TermRef::Original(fp),
        right: fresh_fp,
        literal: SatLiteral {
            variable: 0,
            positive: true,
        },
    }));
    assert_eq!(
        outcome,
        CertificateOutcome::Rejected(CertificateError::UnknownTerm)
    );
}

fn equality_scope(
    builder: &mut CertificateBuilder,
    checker: &mut CertificateChecker<'_>,
    terms: Terms,
) -> ScopeId {
    let (scope, step) = builder.guarded_scope(
        vec![terms.equality_assertion, terms.disequality_assertion].into_boxed_slice(),
        Box::new([]),
    );
    accept(checker, step);
    scope
}

fn conflict_prefix<'a>(
    snapshot: &'a QuerySnapshot,
    terms: Terms,
    requested: UnsatEvidenceLevel,
) -> (
    CertificateBuilder,
    CertificateChecker<'a>,
    ScopeId,
    AcceptedStepId,
    AcceptedStepId,
    AcceptedStepId,
    AcceptedStepId,
) {
    let (mut builder, mut checker) = start(snapshot, requested);
    let scope = equality_scope(&mut builder, &mut checker, terms);
    let equality_root = accept(
        &mut checker,
        builder.step(CertificateRule::OriginalRoot {
            occurrence: InputOccurrence::Assertion(terms.equality_assertion),
            term: TermRef::Original(terms.equal_ab),
        }),
    );
    let disequality_root = accept(
        &mut checker,
        builder.step(CertificateRule::OriginalRoot {
            occurrence: InputOccurrence::Assertion(terms.disequality_assertion),
            term: TermRef::Original(terms.not_equal_fa_fb),
        }),
    );
    let equality = snapshot.term(terms.equal_fa_fb).unwrap();
    let clause = vec![
        Literal::negative(AtomRef::Term(TermRef::Original(terms.equal_ab))),
        Literal::positive(AtomRef::Term(TermRef::Original(terms.equal_fa_fb))),
    ]
    .into_boxed_slice();
    let payload = TheoryPayload::QfUfOrderedConflict {
        literals: vec![
            QfUfNode::Term(TermRef::Original(terms.equal_ab)),
            QfUfNode::Term(TermRef::Original(terms.equal_fa_fb)),
        ]
        .into_boxed_slice(),
        steps: vec![QfUfOrderedStep::Congruence {
            left: QfUfNode::Term(TermRef::Original(equality.arguments[0])),
            right: QfUfNode::Term(TermRef::Original(equality.arguments[1])),
            swapped: false,
        }]
        .into_boxed_slice(),
    };
    let implied = accept(
        &mut checker,
        builder.theory_lemma(clause.clone(), payload.clone(), scope),
    );
    let conflict = accept(&mut checker, builder.theory_lemma(clause, payload, scope));
    (
        builder,
        checker,
        scope,
        equality_root,
        disequality_root,
        implied,
        conflict,
    )
}

#[test]
fn bounded_qf_uf_stream_round_trips_with_live_state_below_emitted_steps() {
    let (_session, snapshot, terms) = fixture();
    let (mut builder, mut checker, scope, equality_root, disequality_root, implied, conflict) =
        conflict_prefix(&snapshot, terms, UnsatEvidenceLevel::Lemma);
    let learned = accept(
        &mut checker,
        builder.trusted_learned_clause(Box::new([]), scope),
    );
    accept(
        &mut checker,
        builder.step(CertificateRule::Delete {
            steps: vec![equality_root, disequality_root, implied, conflict].into_boxed_slice(),
        }),
    );
    assert!(checker.live_step_count() < checker.emitted_step_count() as usize);
    assert!(checker.peak_live_step_count() < checker.emitted_step_count() as usize + 4);
    accept(
        &mut checker,
        builder.step(CertificateRule::FinalConflict {
            premise: learned,
            requested: UnsatEvidenceLevel::Lemma,
        }),
    );
    assert_eq!(checker.certified_level(), Some(UnsatEvidenceLevel::Lemma));
}

#[test]
fn fresh_term_and_atom_identity_reuse_rejects_after_delete() {
    let (_session, snapshot, terms) = fixture();
    let (mut builder, mut checker) = start(&snapshot, UnsatEvidenceLevel::Lemma);
    let (fresh, step) = builder.fresh_term(
        snapshot.bool_sort(),
        Operator::BoolConst(false),
        Box::new([]),
    );
    let introduced = accept(&mut checker, step);
    accept(
        &mut checker,
        builder.step(CertificateRule::Delete {
            steps: vec![introduced].into_boxed_slice(),
        }),
    );
    assert_eq!(
        checker.submit(builder.step(CertificateRule::FreshTerm {
            id: fresh,
            sort: snapshot.bool_sort(),
            operator: Operator::BoolConst(false),
            arguments: Box::new([]),
        })),
        CertificateOutcome::Rejected(CertificateError::FreshTermOutOfOrder {
            expected: 1,
            actual: 0,
        })
    );

    let (mut builder, mut checker) = start(&snapshot, UnsatEvidenceLevel::Lemma);
    let atom = FreshAtomId::new(0);
    let clauses = not_definition(atom, terms.equal_fa_fb);
    let (fresh, step) = builder.definitional_cnf(
        TermRef::Original(terms.not_equal_fa_fb),
        DefinitionDirection::Both,
        clauses.clone(),
        ScopeId::FULL,
    );
    assert_eq!(fresh, atom);
    let introduced = accept(&mut checker, step);
    accept(
        &mut checker,
        builder.step(CertificateRule::Delete {
            steps: vec![introduced].into_boxed_slice(),
        }),
    );
    assert_eq!(
        checker.submit(builder.step(CertificateRule::DefinitionalCnf {
            defined: fresh,
            term: TermRef::Original(terms.not_equal_fa_fb),
            direction: DefinitionDirection::Both,
            clauses,
            scope: ScopeId::FULL,
        })),
        CertificateOutcome::Rejected(CertificateError::FreshAtomOutOfOrder {
            expected: 1,
            actual: 0,
        })
    );
}

fn not_definition(atom: FreshAtomId, argument: Term) -> Box<[Clause]> {
    vec![
        vec![
            Literal::negative(AtomRef::Fresh(atom)),
            Literal::negative(AtomRef::Term(TermRef::Original(argument))),
        ]
        .into_boxed_slice(),
        vec![
            Literal::positive(AtomRef::Fresh(atom)),
            Literal::positive(AtomRef::Term(TermRef::Original(argument))),
        ]
        .into_boxed_slice(),
    ]
    .into_boxed_slice()
}

fn definition_outcome(
    snapshot: &QuerySnapshot,
    term: Term,
    direction: DefinitionDirection,
    clauses: Box<[Clause]>,
) -> CertificateOutcome {
    let (mut builder, mut checker) = start(snapshot, UnsatEvidenceLevel::Lemma);
    let (_, step) =
        builder.definitional_cnf(TermRef::Original(term), direction, clauses, ScopeId::FULL);
    checker.submit(step)
}

fn merge_definition_directions(forward: &[Clause], reverse: &[Clause]) -> Box<[Clause]> {
    let mut clauses = forward.to_vec();
    for clause in reverse {
        if !clauses.contains(clause) {
            clauses.push(clause.clone());
        }
    }
    clauses.into_boxed_slice()
}

#[test]
fn all_qf_uf_definitions_are_exact() {
    let mut session = Session::new();
    let p_decl = session.declare("dp", &[], session.bool_sort()).unwrap();
    let q_decl = session.declare("dq", &[], session.bool_sort()).unwrap();
    let r_decl = session.declare("dr", &[], session.bool_sort()).unwrap();
    let p = session.apply(p_decl, &[]).unwrap();
    let q = session.apply(q_decl, &[]).unwrap();
    let r = session.apply(r_decl, &[]).unwrap();
    let truth = session.bool_const(true).unwrap();
    let falsehood = session.bool_const(false).unwrap();
    let not_p = session.construct(Operator::Not, &[p]).unwrap();
    let and = session.construct(Operator::And, &[p, q]).unwrap();
    let or = session.construct(Operator::Or, &[p, q]).unwrap();
    let implies = session.construct(Operator::Implies, &[p, q]).unwrap();
    let xor = session.construct(Operator::Xor, &[p, q]).unwrap();
    let equal = session.construct(Operator::Equal, &[p, q]).unwrap();
    let distinct = session.construct(Operator::Distinct, &[p, q]).unwrap();
    let wide_distinct = session.construct(Operator::Distinct, &[p, q, r]).unwrap();
    let ite = session.construct(Operator::Ite, &[p, q, r]).unwrap();
    for term in [
        truth,
        falsehood,
        not_p,
        and,
        or,
        implies,
        xor,
        equal,
        distinct,
        wide_distinct,
        ite,
    ] {
        session.assert(term, None).unwrap();
    }
    let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
    let defined = AtomRef::Fresh(FreshAtomId::new(0));
    let term = |term| AtomRef::Term(TermRef::Original(term));
    let literal = |atom, positive| Literal { atom, positive };
    let clause = |literals: Vec<Literal>| literals.into_boxed_slice();
    let cases = vec![
        (
            truth,
            Vec::<Clause>::new(),
            vec![clause(vec![literal(defined, true)])],
        ),
        (
            falsehood,
            vec![clause(vec![literal(defined, false)])],
            Vec::<Clause>::new(),
        ),
        (
            not_p,
            vec![clause(vec![
                literal(defined, false),
                literal(term(p), false),
            ])],
            vec![clause(vec![literal(defined, true), literal(term(p), true)])],
        ),
        (
            and,
            vec![
                clause(vec![literal(defined, false), literal(term(p), true)]),
                clause(vec![literal(defined, false), literal(term(q), true)]),
            ],
            vec![clause(vec![
                literal(defined, true),
                literal(term(p), false),
                literal(term(q), false),
            ])],
        ),
        (
            or,
            vec![clause(vec![
                literal(defined, false),
                literal(term(p), true),
                literal(term(q), true),
            ])],
            vec![
                clause(vec![literal(defined, true), literal(term(p), false)]),
                clause(vec![literal(defined, true), literal(term(q), false)]),
            ],
        ),
        (
            implies,
            vec![clause(vec![
                literal(defined, false),
                literal(term(p), false),
                literal(term(q), true),
            ])],
            vec![
                clause(vec![literal(defined, true), literal(term(p), true)]),
                clause(vec![literal(defined, true), literal(term(q), false)]),
            ],
        ),
        (
            xor,
            vec![
                clause(vec![
                    literal(defined, false),
                    literal(term(p), true),
                    literal(term(q), true),
                ]),
                clause(vec![
                    literal(defined, false),
                    literal(term(p), false),
                    literal(term(q), false),
                ]),
            ],
            vec![
                clause(vec![
                    literal(defined, true),
                    literal(term(p), true),
                    literal(term(q), false),
                ]),
                clause(vec![
                    literal(defined, true),
                    literal(term(p), false),
                    literal(term(q), true),
                ]),
            ],
        ),
        (
            equal,
            vec![
                clause(vec![
                    literal(defined, false),
                    literal(term(p), false),
                    literal(term(q), true),
                ]),
                clause(vec![
                    literal(defined, false),
                    literal(term(p), true),
                    literal(term(q), false),
                ]),
            ],
            vec![
                clause(vec![
                    literal(defined, true),
                    literal(term(p), true),
                    literal(term(q), true),
                ]),
                clause(vec![
                    literal(defined, true),
                    literal(term(p), false),
                    literal(term(q), false),
                ]),
            ],
        ),
        (
            distinct,
            vec![
                clause(vec![
                    literal(defined, false),
                    literal(term(p), true),
                    literal(term(q), true),
                ]),
                clause(vec![
                    literal(defined, false),
                    literal(term(p), false),
                    literal(term(q), false),
                ]),
            ],
            vec![
                clause(vec![
                    literal(defined, true),
                    literal(term(p), true),
                    literal(term(q), false),
                ]),
                clause(vec![
                    literal(defined, true),
                    literal(term(p), false),
                    literal(term(q), true),
                ]),
            ],
        ),
        (
            wide_distinct,
            vec![clause(vec![literal(defined, false)])],
            Vec::<Clause>::new(),
        ),
        (
            ite,
            vec![
                clause(vec![
                    literal(defined, false),
                    literal(term(p), false),
                    literal(term(q), true),
                ]),
                clause(vec![
                    literal(defined, false),
                    literal(term(p), true),
                    literal(term(r), true),
                ]),
            ],
            vec![
                clause(vec![
                    literal(defined, true),
                    literal(term(p), false),
                    literal(term(q), false),
                ]),
                clause(vec![
                    literal(defined, true),
                    literal(term(p), true),
                    literal(term(r), false),
                ]),
            ],
        ),
    ];

    for (formula, forward, reverse) in cases {
        let both = merge_definition_directions(&forward, &reverse);
        for (direction, expected) in [
            (DefinitionDirection::Forward, forward.into_boxed_slice()),
            (DefinitionDirection::Reverse, reverse.into_boxed_slice()),
            (DefinitionDirection::Both, both),
        ] {
            assert!(matches!(
                definition_outcome(&snapshot, formula, direction, expected.clone()),
                CertificateOutcome::Accepted(_)
            ));

            let mut changed = expected.to_vec();
            if let Some(literal) = changed.first_mut().and_then(|clause| clause.first_mut()) {
                literal.positive = !literal.positive;
            } else {
                changed.push(clause(vec![literal(defined, true)]));
            }
            assert_eq!(
                definition_outcome(&snapshot, formula, direction, changed.into_boxed_slice()),
                CertificateOutcome::Rejected(CertificateError::InvalidDefinition)
            );

            let mut changed = expected.to_vec();
            if changed.is_empty() {
                changed.push(clause(vec![literal(defined, true)]));
            } else {
                changed.pop();
            }
            assert_eq!(
                definition_outcome(&snapshot, formula, direction, changed.into_boxed_slice()),
                CertificateOutcome::Rejected(CertificateError::InvalidDefinition)
            );

            let mut changed = expected.to_vec();
            if let Some(first) = changed.first().cloned() {
                changed.push(first);
            } else {
                changed.push(clause(vec![literal(defined, true)]));
            }
            assert_eq!(
                definition_outcome(&snapshot, formula, direction, changed.into_boxed_slice()),
                CertificateOutcome::Rejected(CertificateError::InvalidDefinition)
            );

            let mut changed = expected.to_vec();
            if changed.len() > 1 {
                changed.swap(0, 1);
            } else if changed.first().is_some_and(|clause| clause.len() > 1) {
                changed[0].swap(0, 1);
            } else {
                continue;
            }
            assert_eq!(
                definition_outcome(&snapshot, formula, direction, changed.into_boxed_slice()),
                CertificateOutcome::Rejected(CertificateError::InvalidDefinition)
            );
        }
    }

    assert_eq!(
        definition_outcome(
            &snapshot,
            p,
            DefinitionDirection::Both,
            not_definition(FreshAtomId::new(0), p),
        ),
        CertificateOutcome::Rejected(CertificateError::InvalidDefinition)
    );
    assert_eq!(
        definition_outcome(
            &snapshot,
            not_p,
            DefinitionDirection::Forward,
            not_definition(FreshAtomId::new(0), p),
        ),
        CertificateOutcome::Rejected(CertificateError::InvalidDefinition)
    );

    let (mut builder, mut checker) = start(&snapshot, UnsatEvidenceLevel::Lemma);
    assert_eq!(
        checker.submit(builder.step(CertificateRule::DefinitionalCnf {
            defined: FreshAtomId::new(1),
            term: TermRef::Original(not_p),
            direction: DefinitionDirection::Both,
            clauses: not_definition(FreshAtomId::new(1), p),
            scope: ScopeId::FULL,
        })),
        CertificateOutcome::Rejected(CertificateError::FreshAtomOutOfOrder {
            expected: 0,
            actual: 1,
        })
    );
}

#[test]
fn changed_generation_assertion_or_assumption_occurrence_rejects() {
    let (mut session, snapshot, terms) = fixture();
    let mut stale_builder = CertificateBuilder::new(&snapshot).unwrap();
    let stale_step = stale_builder.step(CertificateRule::OriginalRoot {
        occurrence: InputOccurrence::Assertion(terms.equality_assertion),
        term: TermRef::Original(terms.equal_ab),
    });
    let stale = CheckBinding::for_snapshot(&snapshot).unwrap();
    let changed_generation = session
        .prepare_query(&[terms.p, terms.not_q, terms.p], CheckLimits::default())
        .unwrap();
    assert!(matches!(
        CertificateChecker::new(&changed_generation, stale, UnsatEvidenceLevel::Lemma),
        Err(CertificateError::BindingMismatch)
    ));
    let current_builder = CertificateBuilder::new(&changed_generation).unwrap();
    let mut current_checker = CertificateChecker::new(
        &changed_generation,
        current_builder.binding().clone(),
        UnsatEvidenceLevel::Lemma,
    )
    .unwrap();
    assert_eq!(
        current_checker.submit(stale_step),
        CertificateOutcome::Rejected(CertificateError::CheckMismatch)
    );

    let changed_assumptions = session
        .prepare_query(&[terms.p], CheckLimits::default())
        .unwrap();
    let old = CheckBinding::for_snapshot(&snapshot).unwrap();
    assert!(matches!(
        CertificateChecker::new(&changed_assumptions, old, UnsatEvidenceLevel::Lemma),
        Err(CertificateError::BindingMismatch)
    ));

    session.assert(terms.q, None).unwrap();
    let changed_assertions = session
        .prepare_query(&[terms.p, terms.not_q, terms.p], CheckLimits::default())
        .unwrap();
    assert!(matches!(
        CertificateChecker::new(
            &changed_assertions,
            CheckBinding::for_snapshot(&snapshot).unwrap(),
            UnsatEvidenceLevel::Lemma,
        ),
        Err(CertificateError::BindingMismatch)
    ));
}

#[test]
fn alien_guard_ordinal_polarity_and_scope_reject() {
    let (_session, snapshot, terms) = fixture();
    let mut other = Session::new();
    let alien_term = other.bool_const(true).unwrap();
    let alien = other.assert(alien_term, None).unwrap();
    let (mut builder, mut checker) = start(&snapshot, UnsatEvidenceLevel::Lemma);
    let (_, step) = builder.guarded_scope(vec![alien].into_boxed_slice(), Box::new([]));
    assert_eq!(
        checker.submit(step),
        CertificateOutcome::Rejected(CertificateError::InvalidGuard)
    );

    let (mut builder, mut checker) = start(&snapshot, UnsatEvidenceLevel::Lemma);
    let mut changed = builder.binding().assumptions()[1];
    changed.negated = !changed.negated;
    let (_, step) = builder.guarded_scope(Box::new([]), vec![changed].into_boxed_slice());
    assert_eq!(
        checker.submit(step),
        CertificateOutcome::Rejected(CertificateError::InvalidGuard)
    );

    let (mut builder, mut checker) = start(&snapshot, UnsatEvidenceLevel::Lemma);
    accept(
        &mut checker,
        builder.step(CertificateRule::OriginalRoot {
            occurrence: InputOccurrence::Assertion(terms.equality_assertion),
            term: TermRef::Original(terms.equal_ab),
        }),
    );
    assert_eq!(
        checker.submit(builder.qf_uf_implied_equality(
            InputOccurrence::Assertion(terms.equality_assertion),
            true,
            TermRef::Original(terms.equal_ab),
            ScopeId::from_raw(99),
        )),
        CertificateOutcome::Rejected(CertificateError::AlienScope)
    );
}

#[test]
fn altered_definitional_clause_and_unknown_rewrite_identity_reject() {
    let (_session, snapshot, terms) = fixture();
    let (mut builder, mut checker) = start(&snapshot, UnsatEvidenceLevel::Lemma);
    let atom = FreshAtomId::new(0);
    let mut clauses = not_definition(atom, terms.equal_fa_fb);
    clauses[0][0].positive = true;
    let (_, step) = builder.definitional_cnf(
        TermRef::Original(terms.not_equal_fa_fb),
        DefinitionDirection::Both,
        clauses,
        ScopeId::FULL,
    );
    assert_eq!(
        checker.submit(step),
        CertificateOutcome::Rejected(CertificateError::InvalidDefinition)
    );

    let (mut builder, mut checker) = start(&snapshot, UnsatEvidenceLevel::Lemma);
    assert_eq!(
        checker.submit(builder.step(CertificateRule::Rewrite {
            rule: RewriteRuleId::from_raw(999),
            from: TermRef::Original(terms.equal_ab),
            to: TermRef::Original(terms.equal_ab),
            premises: Box::new([]),
            scope: ScopeId::FULL,
        })),
        CertificateOutcome::Rejected(CertificateError::UnknownRewriteRule)
    );
}

fn rewrite_outcome(
    snapshot: &QuerySnapshot,
    rule: RewriteRuleId,
    from: Term,
    to: Term,
) -> CertificateOutcome {
    let (mut builder, mut checker) = start(snapshot, UnsatEvidenceLevel::Lemma);
    checker.submit(builder.rewrite(
        rule,
        TermRef::Original(from),
        TermRef::Original(to),
        Box::new([]),
        ScopeId::FULL,
    ))
}

#[test]
fn all_emitted_qf_uf_rewrite_ids_are_checked() {
    let mut session = Session::new();
    let sort = session.declare_sort("RewriteU").unwrap();
    let a_decl = session.declare("ra", &[], sort).unwrap();
    let b_decl = session.declare("rb", &[], sort).unwrap();
    let p_decl = session.declare("rp", &[], session.bool_sort()).unwrap();
    let a = session.apply(a_decl, &[]).unwrap();
    let b = session.apply(b_decl, &[]).unwrap();
    let p = session.apply(p_decl, &[]).unwrap();
    let not_p = session.construct(Operator::Not, &[p]).unwrap();
    let not_not_p = session.construct(Operator::Not, &[not_p]).unwrap();
    let equal_aa = session.construct(Operator::Equal, &[a, a]).unwrap();
    let equal_ab = session.construct(Operator::Equal, &[a, b]).unwrap();
    let equal_ba = session.construct(Operator::Equal, &[b, a]).unwrap();
    let truth = session.bool_const(true).unwrap();
    let roots = [not_not_p, equal_aa, equal_ab, equal_ba, truth, p];
    let assertions = roots
        .iter()
        .map(|&root| session.assert(root, None).unwrap())
        .collect::<Vec<_>>();
    let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
    let cases = [
        (RewriteRuleId::DOUBLE_NEGATION, not_not_p, p),
        (RewriteRuleId::REFLEXIVE_EQUALITY, equal_aa, truth),
        (RewriteRuleId::EQUALITY_SYMMETRY, equal_ab, equal_ba),
    ];
    assert_eq!(RewriteRuleId::ALL.len(), cases.len());
    let ids = RewriteRuleId::ALL
        .iter()
        .map(|rule| rule.raw())
        .collect::<HashSet<_>>();
    assert_eq!(ids.len(), RewriteRuleId::ALL.len());

    for (index, (rule, from, to)) in cases.into_iter().enumerate() {
        assert_eq!(RewriteRuleId::ALL[index], rule);
        assert!(matches!(
            rewrite_outcome(&snapshot, rule, from, to),
            CertificateOutcome::Accepted(_)
        ));
        assert_eq!(
            rewrite_outcome(&snapshot, rule, p, to),
            CertificateOutcome::Rejected(CertificateError::InvalidRewrite)
        );
        assert_eq!(
            rewrite_outcome(&snapshot, rule, from, if to == p { truth } else { p },),
            CertificateOutcome::Rejected(CertificateError::InvalidRewrite)
        );
        let wrong_rule = cases[(index + 1) % cases.len()].0;
        assert_eq!(
            rewrite_outcome(&snapshot, wrong_rule, from, to),
            CertificateOutcome::Rejected(CertificateError::InvalidRewrite)
        );

        let (mut builder, mut checker) = start(&snapshot, UnsatEvidenceLevel::Lemma);
        let premise = accept(
            &mut checker,
            builder.step(CertificateRule::OriginalRoot {
                occurrence: InputOccurrence::Assertion(assertions[index]),
                term: TermRef::Original(roots[index]),
            }),
        );
        assert_eq!(
            checker.submit(builder.rewrite(
                rule,
                TermRef::Original(from),
                TermRef::Original(to),
                vec![premise].into_boxed_slice(),
                ScopeId::FULL,
            )),
            CertificateOutcome::Rejected(CertificateError::InvalidRewrite)
        );
    }

    assert_eq!(
        rewrite_outcome(&snapshot, RewriteRuleId::from_raw(999), equal_ab, equal_ba,),
        CertificateOutcome::Rejected(CertificateError::UnknownRewriteRule)
    );
}

#[derive(Clone, Copy)]
struct EufTerms {
    a: Term,
    b: Term,
    c: Term,
    fa: Term,
    fb: Term,
    ffa: Term,
    ffb: Term,
    ga: Term,
    hac: Term,
    hbc: Term,
    pa: Term,
    pb: Term,
    equal_ab: Term,
    equal_ba: Term,
    equal_bc: Term,
    equal_ac: Term,
    equal_fafb: Term,
    equal_ffa_ffb: Term,
    equal_hac_hbc: Term,
}

fn euf_fixture() -> (Session, QuerySnapshot, EufTerms) {
    let mut session = Session::new();
    let sort = session.declare_sort("WitnessU").unwrap();
    let a_decl = session.declare("wa", &[], sort).unwrap();
    let b_decl = session.declare("wb", &[], sort).unwrap();
    let c_decl = session.declare("wc", &[], sort).unwrap();
    let f_decl = session.declare("wf", &[sort], sort).unwrap();
    let g_decl = session.declare("wg", &[sort], sort).unwrap();
    let h_decl = session.declare("wh", &[sort, sort], sort).unwrap();
    let pred_decl = session.declare("wp", &[sort], session.bool_sort()).unwrap();
    let a = session.apply(a_decl, &[]).unwrap();
    let b = session.apply(b_decl, &[]).unwrap();
    let c = session.apply(c_decl, &[]).unwrap();
    let fa = session.apply(f_decl, &[a]).unwrap();
    let fb = session.apply(f_decl, &[b]).unwrap();
    let ffa = session.apply(f_decl, &[fa]).unwrap();
    let ffb = session.apply(f_decl, &[fb]).unwrap();
    let ga = session.apply(g_decl, &[a]).unwrap();
    let hac = session.apply(h_decl, &[a, c]).unwrap();
    let hbc = session.apply(h_decl, &[b, c]).unwrap();
    let pa = session.apply(pred_decl, &[a]).unwrap();
    let pb = session.apply(pred_decl, &[b]).unwrap();
    let equal_ab = session.construct(Operator::Equal, &[a, b]).unwrap();
    let equal_ba = session.construct(Operator::Equal, &[b, a]).unwrap();
    let equal_bc = session.construct(Operator::Equal, &[b, c]).unwrap();
    let equal_ac = session.construct(Operator::Equal, &[a, c]).unwrap();
    let equal_fafb = session.construct(Operator::Equal, &[fa, fb]).unwrap();
    let equal_gafb = session.construct(Operator::Equal, &[ga, fb]).unwrap();
    let equal_ffa_ffb = session.construct(Operator::Equal, &[ffa, ffb]).unwrap();
    let equal_hac_hbc = session.construct(Operator::Equal, &[hac, hbc]).unwrap();
    for root in [
        equal_ab,
        equal_ba,
        equal_bc,
        equal_ac,
        equal_fafb,
        equal_gafb,
        equal_ffa_ffb,
        equal_hac_hbc,
        pa,
        pb,
    ] {
        session.assert(root, None).unwrap();
    }
    let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
    (
        session,
        snapshot,
        EufTerms {
            a,
            b,
            c,
            fa,
            fb,
            ffa,
            ffb,
            ga,
            hac,
            hbc,
            pa,
            pb,
            equal_ab,
            equal_ba,
            equal_bc,
            equal_ac,
            equal_fafb,
            equal_ffa_ffb,
            equal_hac_hbc,
        },
    )
}

fn theory_outcome(
    snapshot: &QuerySnapshot,
    clause: Clause,
    payload: TheoryPayload,
) -> CertificateOutcome {
    let (mut builder, mut checker) = start(snapshot, UnsatEvidenceLevel::Lemma);
    checker.submit(builder.theory_lemma(clause, payload, ScopeId::FULL))
}

#[test]
fn conditional_euf_premises_are_clause_bound() {
    let (_session, snapshot, terms) = euf_fixture();
    let node = |term| QfUfNode::Term(TermRef::Original(term));
    let negative = |term| Literal::negative(AtomRef::Term(TermRef::Original(term)));
    let positive = |term| Literal::positive(AtomRef::Term(TermRef::Original(term)));
    let congruence = |left, right| QfUfOrderedStep::Congruence {
        left: node(left),
        right: node(right),
        swapped: false,
    };
    let payload =
        |literals: Vec<QfUfNode>, steps: Vec<QfUfOrderedStep>| TheoryPayload::QfUfOrderedConflict {
            literals: literals.into_boxed_slice(),
            steps: steps.into_boxed_slice(),
        };
    let transitive_clause = vec![
        negative(terms.equal_ab),
        negative(terms.equal_bc),
        positive(terms.equal_ac),
    ]
    .into_boxed_slice();
    let transitive_nodes = vec![
        node(terms.equal_ab),
        node(terms.equal_bc),
        node(terms.equal_ac),
    ];
    assert!(matches!(
        theory_outcome(
            &snapshot,
            transitive_clause.clone(),
            payload(transitive_nodes.clone(), vec![]),
        ),
        CertificateOutcome::Accepted(_)
    ));
    assert!(matches!(
        theory_outcome(
            &snapshot,
            vec![
                negative(terms.equal_ba),
                negative(terms.equal_bc),
                positive(terms.equal_ac)
            ]
            .into_boxed_slice(),
            payload(
                vec![
                    node(terms.equal_ba),
                    node(terms.equal_bc),
                    node(terms.equal_ac)
                ],
                vec![]
            ),
        ),
        CertificateOutcome::Accepted(_)
    ));
    assert_eq!(
        theory_outcome(
            &snapshot,
            vec![negative(terms.equal_ab), positive(terms.equal_ac)].into_boxed_slice(),
            payload(vec![node(terms.equal_ab), node(terms.equal_ac)], vec![]),
        ),
        CertificateOutcome::Rejected(CertificateError::InvalidQfUfWitness)
    );
    let mut reordered = transitive_nodes.clone();
    reordered.swap(0, 1);
    assert_eq!(
        theory_outcome(
            &snapshot,
            transitive_clause.clone(),
            payload(reordered, vec![])
        ),
        CertificateOutcome::Rejected(CertificateError::InvalidQfUfWitness)
    );
    let mut conclusion_as_premise = transitive_nodes.clone();
    conclusion_as_premise[0] = node(terms.equal_ac);
    assert_eq!(
        theory_outcome(
            &snapshot,
            transitive_clause.clone(),
            payload(conclusion_as_premise, vec![]),
        ),
        CertificateOutcome::Rejected(CertificateError::InvalidQfUfWitness)
    );
    let mut wrong_polarity = transitive_clause.clone();
    wrong_polarity[0].positive = true;
    assert_eq!(
        theory_outcome(
            &snapshot,
            wrong_polarity,
            payload(transitive_nodes.clone(), vec![])
        ),
        CertificateOutcome::Rejected(CertificateError::InvalidQfUfWitness)
    );
    let mut wrong_target = transitive_nodes.clone();
    wrong_target[2] = QfUfNode::Equality([
        QfUfTerm::Term(TermRef::Original(terms.a)),
        QfUfTerm::Term(TermRef::Original(terms.b)),
    ]);
    assert_eq!(
        theory_outcome(
            &snapshot,
            transitive_clause.clone(),
            payload(wrong_target, vec![])
        ),
        CertificateOutcome::Rejected(CertificateError::InvalidQfUfWitness)
    );
    let mut wrong_conclusion = transitive_nodes;
    wrong_conclusion[2] = node(terms.equal_bc);
    assert_eq!(
        theory_outcome(
            &snapshot,
            transitive_clause,
            payload(wrong_conclusion, vec![])
        ),
        CertificateOutcome::Rejected(CertificateError::InvalidQfUfWitness)
    );

    let unary_clause =
        vec![negative(terms.equal_ab), positive(terms.equal_fafb)].into_boxed_slice();
    let unary_nodes = vec![node(terms.equal_ab), node(terms.equal_fafb)];
    let unary_steps = vec![congruence(terms.fa, terms.fb)];
    assert!(matches!(
        theory_outcome(
            &snapshot,
            unary_clause.clone(),
            payload(unary_nodes.clone(), unary_steps.clone())
        ),
        CertificateOutcome::Accepted(_)
    ));
    let (mut builder, mut checker) = start(&snapshot, UnsatEvidenceLevel::Lemma);
    accept(
        &mut checker,
        builder.theory_lemma(
            unary_clause.clone(),
            payload(unary_nodes.clone(), unary_steps.clone()),
            ScopeId::FULL,
        ),
    );
    assert_eq!(
        checker.submit(builder.theory_lemma(
            vec![positive(terms.equal_fafb)].into_boxed_slice(),
            payload(vec![node(terms.equal_fafb)], unary_steps.clone()),
            ScopeId::FULL,
        )),
        CertificateOutcome::Rejected(CertificateError::InvalidQfUfWitness)
    );
    assert!(matches!(
        theory_outcome(
            &snapshot,
            vec![negative(terms.equal_ab), positive(terms.equal_hac_hbc)].into_boxed_slice(),
            payload(
                vec![node(terms.equal_ab), node(terms.equal_hac_hbc)],
                vec![congruence(terms.hac, terms.hbc)]
            ),
        ),
        CertificateOutcome::Accepted(_)
    ));
    assert_eq!(
        theory_outcome(
            &snapshot,
            vec![negative(terms.equal_ac), positive(terms.equal_hac_hbc)].into_boxed_slice(),
            payload(
                vec![node(terms.equal_ac), node(terms.equal_hac_hbc)],
                vec![congruence(terms.hac, terms.hbc)]
            ),
        ),
        CertificateOutcome::Rejected(CertificateError::InvalidQfUfWitness)
    );
    let nested_clause =
        vec![negative(terms.equal_ab), positive(terms.equal_ffa_ffb)].into_boxed_slice();
    let nested_nodes = vec![node(terms.equal_ab), node(terms.equal_ffa_ffb)];
    assert!(matches!(
        theory_outcome(
            &snapshot,
            nested_clause.clone(),
            payload(
                nested_nodes.clone(),
                vec![
                    congruence(terms.fa, terms.fb),
                    congruence(terms.ffa, terms.ffb)
                ]
            ),
        ),
        CertificateOutcome::Accepted(_)
    ));
    assert_eq!(
        theory_outcome(
            &snapshot,
            nested_clause,
            payload(nested_nodes, vec![congruence(terms.ffa, terms.ffb)]),
        ),
        CertificateOutcome::Rejected(CertificateError::InvalidQfUfWitness)
    );
    assert_eq!(
        theory_outcome(
            &snapshot,
            unary_clause.clone(),
            payload(unary_nodes.clone(), vec![congruence(terms.ga, terms.fb)]),
        ),
        CertificateOutcome::Rejected(CertificateError::InvalidQfUfWitness)
    );
    assert!(matches!(
        theory_outcome(
            &snapshot,
            vec![
                negative(terms.equal_ab),
                negative(terms.pa),
                positive(terms.pb)
            ]
            .into_boxed_slice(),
            payload(
                vec![node(terms.equal_ab), node(terms.pa), node(terms.pb)],
                vec![congruence(terms.pb, terms.pa)]
            ),
        ),
        CertificateOutcome::Accepted(_)
    ));
    let mut wrong_disequality = unary_clause;
    wrong_disequality[1].positive = false;
    assert_eq!(
        theory_outcome(
            &snapshot,
            wrong_disequality,
            payload(unary_nodes, unary_steps)
        ),
        CertificateOutcome::Rejected(CertificateError::InvalidQfUfWitness)
    );
    let mut alien_session = Session::new();
    let alien = alien_session.bool_const(true).unwrap();
    assert_eq!(
        theory_outcome(
            &snapshot,
            vec![positive(alien)].into_boxed_slice(),
            payload(vec![node(alien)], vec![])
        ),
        CertificateOutcome::Rejected(CertificateError::InvalidTheoryLemma)
    );
}

#[test]
fn implied_equality_recomputes_bound_case_analysis() {
    let mut session = Session::new();
    let sort = session.declare_sort("ImpliedU").unwrap();
    let a_decl = session.declare("ia", &[], sort).unwrap();
    let b_decl = session.declare("ib", &[], sort).unwrap();
    let c_decl = session.declare("ic", &[], sort).unwrap();
    let d_decl = session.declare("id", &[], sort).unwrap();
    let p_decl = session.declare("ip", &[], session.bool_sort()).unwrap();
    let a = session.apply(a_decl, &[]).unwrap();
    let b = session.apply(b_decl, &[]).unwrap();
    let c = session.apply(c_decl, &[]).unwrap();
    let d = session.apply(d_decl, &[]).unwrap();
    let p = session.apply(p_decl, &[]).unwrap();
    let not_p = session.construct(Operator::Not, &[p]).unwrap();
    let equal_ab = session.construct(Operator::Equal, &[a, b]).unwrap();
    let equal_bc = session.construct(Operator::Equal, &[b, c]).unwrap();
    let equal_ac = session.construct(Operator::Equal, &[a, c]).unwrap();
    let equal_bd = session.construct(Operator::Equal, &[b, d]).unwrap();
    let equal_cd = session.construct(Operator::Equal, &[c, d]).unwrap();
    let equal_ad = session.construct(Operator::Equal, &[a, d]).unwrap();
    let distinct_ab = session.construct(Operator::Distinct, &[a, b]).unwrap();
    let not_distinct = session.construct(Operator::Not, &[distinct_ab]).unwrap();
    let conjunction = session
        .construct(Operator::And, &[equal_ab, equal_bc])
        .unwrap();
    let guarded_equal = session.construct(Operator::And, &[equal_ab, p]).unwrap();
    let disjunction = session
        .construct(Operator::Or, &[equal_ab, guarded_equal])
        .unwrap();
    let implication = session
        .construct(Operator::Implies, &[distinct_ab, equal_ab])
        .unwrap();
    let xor = session
        .construct(Operator::Xor, &[equal_ab, equal_ab])
        .unwrap();
    let not_equal_ab = session.construct(Operator::Not, &[equal_ab]).unwrap();
    let boolean_equality = session
        .construct(Operator::Equal, &[equal_ab, not_equal_ab])
        .unwrap();
    let ite = session
        .construct(Operator::Ite, &[p, equal_ab, equal_ab])
        .unwrap();
    let left_diamond = session
        .construct(Operator::And, &[equal_ab, equal_bd])
        .unwrap();
    let right_diamond = session
        .construct(Operator::And, &[equal_ac, equal_cd])
        .unwrap();
    let diamond = session
        .construct(Operator::Or, &[left_diamond, right_diamond])
        .unwrap();
    let roots = [
        not_distinct,
        conjunction,
        disjunction,
        implication,
        xor,
        boolean_equality,
        ite,
        diamond,
    ];
    let root_ids = roots
        .iter()
        .map(|&root| session.assert(root, None).unwrap())
        .collect::<Vec<_>>();
    session.assert(equal_ad, None).unwrap();
    let p_id = session.assert(p, None).unwrap();
    let snapshot = session
        .prepare_query(&[not_p], CheckLimits::default())
        .unwrap();
    let targets = [
        equal_ab, equal_ac, equal_ab, equal_ab, equal_ab, equal_ab, equal_ab, equal_ad,
    ];
    for (&source, &equality) in root_ids.iter().zip(&targets) {
        let (mut builder, mut checker) = start(&snapshot, UnsatEvidenceLevel::Lemma);
        for _ in 0..3 {
            assert!(matches!(
                checker.submit(builder.qf_uf_implied_equality(
                    InputOccurrence::Assertion(source),
                    true,
                    TermRef::Original(equality),
                    ScopeId::FULL,
                )),
                CertificateOutcome::Accepted(_)
            ));
        }
        assert_eq!(checker.abstraction_builds, 1);
    }

    let (mut builder, mut checker) = start(&snapshot, UnsatEvidenceLevel::Lemma);
    assert_eq!(
        checker.submit(builder.qf_uf_implied_equality(
            InputOccurrence::Assertion(p_id),
            true,
            TermRef::Original(equal_ab),
            ScopeId::FULL,
        )),
        CertificateOutcome::Rejected(CertificateError::InvalidImpliedEquality)
    );

    let (mut builder, mut checker) = start(&snapshot, UnsatEvidenceLevel::Lemma);
    assert_eq!(
        checker.submit(builder.qf_uf_implied_equality(
            InputOccurrence::Assertion(root_ids[1]),
            true,
            TermRef::Original(equal_ad),
            ScopeId::FULL,
        )),
        CertificateOutcome::Rejected(CertificateError::InvalidImpliedEquality)
    );

    let (mut builder, mut checker) = start(&snapshot, UnsatEvidenceLevel::Lemma);
    assert_eq!(
        checker.submit(builder.qf_uf_implied_equality(
            InputOccurrence::Assertion(root_ids[0]),
            false,
            TermRef::Original(equal_ab),
            ScopeId::FULL,
        )),
        CertificateOutcome::Rejected(CertificateError::InvalidImpliedEquality)
    );

    let (mut builder, mut checker) = start(&snapshot, UnsatEvidenceLevel::Lemma);
    assert_eq!(
        checker.submit(builder.qf_uf_implied_equality(
            InputOccurrence::Assumption(0),
            false,
            TermRef::Original(equal_ab),
            ScopeId::FULL,
        )),
        CertificateOutcome::Rejected(CertificateError::InvalidImpliedEquality)
    );

    let (mut builder, mut checker) = start(&snapshot, UnsatEvidenceLevel::Lemma);
    assert_eq!(
        checker.submit(builder.qf_uf_implied_equality(
            InputOccurrence::Assumption(0),
            true,
            TermRef::Original(equal_ab),
            ScopeId::FULL,
        )),
        CertificateOutcome::Rejected(CertificateError::InvalidImpliedEquality)
    );

    let (mut builder, mut checker) = start(&snapshot, UnsatEvidenceLevel::Lemma);
    let (scope, step) = builder.guarded_scope(
        vec![p_id].into_boxed_slice(),
        builder.binding().assumptions().to_vec().into_boxed_slice(),
    );
    accept(&mut checker, step);
    assert_eq!(
        checker.submit(builder.qf_uf_implied_equality(
            InputOccurrence::Assertion(root_ids[0]),
            true,
            TermRef::Original(equal_ab),
            scope,
        )),
        CertificateOutcome::Rejected(CertificateError::InvalidImpliedEquality)
    );
}

#[test]
fn implied_equality_control_discards_partial_cache_and_rechecks_scope() {
    use crate::check_control::{CheckControl, StopReason};
    use std::cell::Cell;
    use std::rc::Rc;
    use std::time::Duration;

    let (_session, snapshot, terms) = fixture();
    let (mut builder, mut checker) = start(&snapshot, UnsatEvidenceLevel::Lemma);
    let polls = Rc::new(Cell::new(0));
    let control = CheckControl::with_test_clock(
        &CheckLimits {
            timeout: Some(Duration::from_millis(1)),
            ..CheckLimits::default()
        },
        {
            let polls = Rc::clone(&polls);
            move || {
                polls.set(polls.get() + 1);
                if polls.get() >= 3 {
                    Duration::from_millis(1)
                } else {
                    Duration::ZERO
                }
            }
        },
    );
    let step = builder.qf_uf_implied_equality(
        InputOccurrence::Assertion(terms.equality_assertion),
        true,
        TermRef::Original(terms.equal_ab),
        ScopeId::FULL,
    );
    assert_eq!(
        checker.submit_with_control(step.clone(), &control),
        Err(StopReason::TimedOut)
    );
    assert_eq!(checker.abstraction_builds, 0);
    assert_eq!(checker.emitted_step_count(), 0);
    assert_eq!(checker.live_step_count(), 0);
    let fresh_control = CheckControl::new(&CheckLimits::default());
    assert!(matches!(
        checker.submit_with_control(step, &fresh_control),
        Ok(CertificateOutcome::Accepted(_))
    ));
    assert_eq!(checker.abstraction_builds, 1);
    let repeated = builder.qf_uf_implied_equality(
        InputOccurrence::Assertion(terms.equality_assertion),
        true,
        TermRef::Original(terms.equal_ab),
        ScopeId::FULL,
    );
    assert!(matches!(
        checker.submit_with_control(repeated, &fresh_control),
        Ok(CertificateOutcome::Accepted(_))
    ));
    assert_eq!(checker.abstraction_builds, 1);
    let (scope, guard) = builder.guarded_scope(Box::new([]), Box::new([]));
    accept(&mut checker, guard);
    let alien_scope = builder.qf_uf_implied_equality(
        InputOccurrence::Assertion(terms.equality_assertion),
        true,
        TermRef::Original(terms.equal_ab),
        scope,
    );
    assert_eq!(
        checker.submit_with_control(alien_scope, &fresh_control),
        Ok(CertificateOutcome::Rejected(
            CertificateError::InvalidImpliedEquality
        ))
    );
}

#[test]
fn implied_equality_wide_partition_stop_keeps_submission_retryable() {
    use crate::check_control::{CheckControl, StopReason};
    use std::cell::Cell;
    use std::rc::Rc;
    use std::time::Duration;

    let mut session = Session::new();
    let sort = session.declare_sort("WideU").unwrap();
    let mut equalities = Vec::new();
    for index in 0..256 {
        let a = session.declare(format!("a{index}"), &[], sort).unwrap();
        let b = session.declare(format!("b{index}"), &[], sort).unwrap();
        let a = session.apply(a, &[]).unwrap();
        let b = session.apply(b, &[]).unwrap();
        equalities.push(session.construct(Operator::Equal, &[a, b]).unwrap());
    }
    let root = session.construct(Operator::And, &equalities).unwrap();
    let source = session.assert(root, None).unwrap();
    let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
    let (mut builder, mut checker) = start(&snapshot, UnsatEvidenceLevel::Lemma);
    let polls = Rc::new(Cell::new(0));
    let control = CheckControl::with_test_clock(
        &CheckLimits {
            timeout: Some(Duration::from_millis(1)),
            ..CheckLimits::default()
        },
        {
            let polls = polls.clone();
            move || {
                polls.set(polls.get() + 1);
                if polls.get() >= 2700 {
                    Duration::from_millis(1)
                } else {
                    Duration::ZERO
                }
            }
        },
    );
    let step = builder.qf_uf_implied_equality(
        InputOccurrence::Assertion(source),
        true,
        TermRef::Original(equalities[0]),
        ScopeId::FULL,
    );
    assert_eq!(
        checker.submit_with_control(step.clone(), &control),
        Err(StopReason::TimedOut)
    );
    assert_eq!(polls.get(), 2700);
    assert_eq!(checker.abstraction_builds, 0);
    assert_eq!(checker.emitted_step_count(), 0);
    assert_eq!(checker.live_step_count(), 0);
    let fresh_control = CheckControl::new(&CheckLimits::default());
    assert!(matches!(
        checker.submit_with_control(step, &fresh_control),
        Ok(CertificateOutcome::Accepted(_))
    ));
    assert_eq!(checker.abstraction_builds, 1);
    let repeated = builder.qf_uf_implied_equality(
        InputOccurrence::Assertion(source),
        true,
        TermRef::Original(equalities[255]),
        ScopeId::FULL,
    );
    assert!(matches!(
        checker.submit_with_control(repeated, &fresh_control),
        Ok(CertificateOutcome::Accepted(_))
    ));
    assert_eq!(checker.abstraction_builds, 1);
}

#[test]
#[ignore]
fn certified_partition_stop_overshoot() {
    use crate::check_control::{CheckControl, StopReason};
    use std::cell::Cell;
    use std::rc::Rc;
    use std::time::{Duration, Instant};

    let trigger = std::env::var("PARTITION_STOP_TRIGGER_POLLS")
        .unwrap()
        .parse::<usize>()
        .unwrap();
    let mut session = Session::new();
    let sort = session.declare_sort("StopU").unwrap();
    let mut equalities = Vec::new();
    for index in 0..1024 {
        let a = session
            .declare(format!("stop_a{index}"), &[], sort)
            .unwrap();
        let b = session
            .declare(format!("stop_b{index}"), &[], sort)
            .unwrap();
        let a = session.apply(a, &[]).unwrap();
        let b = session.apply(b, &[]).unwrap();
        equalities.push(session.construct(Operator::Equal, &[a, b]).unwrap());
    }
    let root = session.construct(Operator::And, &equalities).unwrap();
    let source = session.assert(root, None).unwrap();
    let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
    let timeout = Duration::from_micros(100);
    let mut maximum = Duration::ZERO;
    for iteration in 0..12 {
        let (mut builder, mut checker) = start(&snapshot, UnsatEvidenceLevel::Lemma);
        let polls = Rc::new(Cell::new(0));
        let active = Rc::new(Cell::new(None::<Instant>));
        let control = CheckControl::with_test_clock(
            &CheckLimits {
                timeout: Some(timeout),
                ..CheckLimits::default()
            },
            {
                let polls = polls.clone();
                let active = active.clone();
                move || {
                    polls.set(polls.get() + 1);
                    if polls.get() == trigger {
                        active.set(Some(Instant::now()));
                    }
                    active.get().map_or(Duration::ZERO, |start| start.elapsed())
                }
            },
        );
        let step = builder.qf_uf_implied_equality(
            InputOccurrence::Assertion(source),
            true,
            TermRef::Original(equalities[0]),
            ScopeId::FULL,
        );
        assert_eq!(
            checker.submit_with_control(step, &control),
            Err(StopReason::TimedOut)
        );
        let elapsed = active.get().expect("partition phase reached").elapsed();
        let overshoot = elapsed.saturating_sub(timeout);
        maximum = maximum.max(overshoot);
        assert_eq!(checker.abstraction_builds, 0);
        assert_eq!(checker.emitted_step_count(), 0);
        assert_eq!(checker.live_step_count(), 0);
        println!("PARTITION_STOP\titeration={iteration}\telapsed_seconds={:.9}\tovershoot_seconds={:.9}\tpolls={}", elapsed.as_secs_f64(), overshoot.as_secs_f64(), polls.get());
    }
    println!(
        "PARTITION_STOP_MAX\tovershoot_seconds={:.9}",
        maximum.as_secs_f64()
    );
}

#[derive(Clone, Copy)]
struct OrbitTerms {
    a: Term,
    b: Term,
    c: Term,
    x: Term,
    y: Term,
    p: Term,
    q: Term,
    equal_xa: Term,
    equal_xb: Term,
    equal_ya: Term,
    equal_yb: Term,
    range_x: Term,
    range_y: Term,
    range_assertion: AssertionId,
    range_y_assertion: AssertionId,
}

fn orbit_fixture(
    asymmetric_assertion: bool,
    unsupported_assertion: bool,
) -> (Session, QuerySnapshot, OrbitTerms) {
    let mut session = Session::new();
    let sort = session.declare_sort("OrbitU").unwrap();
    let constants = ["a", "b", "c", "x", "y"].map(|name| {
        let declaration = session.declare(name, &[], sort).unwrap();
        session.apply(declaration, &[]).unwrap()
    });
    let [a, b, c, x, y] = constants;
    let equal_xa = session.construct(Operator::Equal, &[x, a]).unwrap();
    let equal_xb = session.construct(Operator::Equal, &[x, b]).unwrap();
    let equal_xc = session.construct(Operator::Equal, &[x, c]).unwrap();
    let equal_ya = session.construct(Operator::Equal, &[y, a]).unwrap();
    let equal_yb = session.construct(Operator::Equal, &[y, b]).unwrap();
    let equal_yc = session.construct(Operator::Equal, &[y, c]).unwrap();
    let range_x = session
        .construct(Operator::Or, &[equal_xa, equal_xb, equal_xc])
        .unwrap();
    let range_y = session
        .construct(Operator::Or, &[equal_ya, equal_yb, equal_yc])
        .unwrap();
    let range_assertion = session.assert(range_x, None).unwrap();
    let range_y_assertion = session.assert(range_y, None).unwrap();
    let asymmetric = session.construct(Operator::Equal, &[a, b]).unwrap();
    if asymmetric_assertion {
        session.assert(asymmetric, None).unwrap();
    }
    if unsupported_assertion {
        let unsupported = session
            .construct(Operator::Implies, &[range_x, range_x])
            .unwrap();
        session.assert(unsupported, None).unwrap();
    }
    let p_declaration = session
        .declare("orbit-p", &[], session.bool_sort())
        .unwrap();
    let q_declaration = session
        .declare("orbit-q", &[], session.bool_sort())
        .unwrap();
    let p = session.apply(p_declaration, &[]).unwrap();
    let q = session.apply(q_declaration, &[]).unwrap();
    let not_q = session.construct(Operator::Not, &[q]).unwrap();
    let assumptions = [p, not_q, p];
    let snapshot = session
        .prepare_query(&assumptions, CheckLimits::default())
        .unwrap();
    (
        session,
        snapshot,
        OrbitTerms {
            a,
            b,
            c,
            x,
            y,
            p,
            q,
            equal_xa,
            equal_xb,
            equal_ya,
            equal_yb,
            range_x,
            range_y,
            range_assertion,
            range_y_assertion,
        },
    )
}

fn orbit_permutation(terms: OrbitTerms) -> QfUfOrbitPermutationV1 {
    QfUfOrbitPermutationV1 {
        members: [terms.a, terms.b, terms.c].map(TermRef::Original).into(),
        transposition: [terms.b, terms.a, terms.c].map(TermRef::Original).into(),
        cycle: [terms.c, terms.a, terms.b].map(TermRef::Original).into(),
    }
}

fn positive_clause(equalities: &[Term]) -> Clause {
    equalities
        .iter()
        .map(|&equality| Literal::positive(AtomRef::Term(TermRef::Original(equality))))
        .collect::<Vec<_>>()
        .into_boxed_slice()
}

fn orbit_root(
    builder: &mut CertificateBuilder,
    checker: &mut CertificateChecker<'_>,
    occurrence: InputOccurrence,
    term: Term,
) -> AcceptedStepId {
    accept(
        checker,
        builder.step(CertificateRule::OriginalRoot {
            occurrence,
            term: TermRef::Original(term),
        }),
    )
}

#[test]
fn qf_uf_orbit_restriction_accepts_real_engine_shape() {
    let (_session, snapshot, terms) = orbit_fixture(false, false);
    let (mut builder, mut checker) = start(&snapshot, UnsatEvidenceLevel::Lemma);
    let x_range = orbit_root(
        &mut builder,
        &mut checker,
        InputOccurrence::Assertion(terms.range_assertion),
        terms.range_x,
    );
    let y_range = orbit_root(
        &mut builder,
        &mut checker,
        InputOccurrence::Assertion(terms.range_y_assertion),
        terms.range_y,
    );
    let block = builder.begin_qf_uf_orbit_block_v1();
    let first = builder.qf_uf_orbit_restriction_v1(
        block,
        0,
        orbit_permutation(terms),
        x_range,
        TermRef::Original(terms.x),
        TermRef::Original(terms.a),
        positive_clause(&[terms.equal_xa]),
    );
    accept(&mut checker, first);
    let second = builder.qf_uf_orbit_restriction_v1(
        block,
        1,
        orbit_permutation(terms),
        y_range,
        TermRef::Original(terms.y),
        TermRef::Original(terms.b),
        positive_clause(&[terms.equal_ya, terms.equal_yb]),
    );
    accept(&mut checker, second);
}

#[test]
fn qf_uf_orbit_restriction_accepts_term_support_and_subset_range() {
    let mut session = Session::new();
    let sort = session.declare_sort("SupportedOrbitU").unwrap();
    let members = ["a", "b", "c", "d"].map(|name| {
        let declaration = session.declare(name, &[], sort).unwrap();
        session.apply(declaration, &[]).unwrap()
    });
    let [a, b, c, d] = members;
    let f = session.declare("f", &[sort], sort).unwrap();
    let applications = members.map(|member| session.apply(f, &[member]).unwrap());
    let mut fa_range = None;
    let mut fa_range_assertion = None;
    let mut fa_equalities = Vec::new();
    for (index, application) in applications.into_iter().enumerate() {
        let equalities = members.map(|member| {
            session
                .construct(Operator::Equal, &[application, member])
                .unwrap()
        });
        let range = session.construct(Operator::Or, &equalities).unwrap();
        let assertion = session.assert(range, None).unwrap();
        if index == 0 {
            fa_range = Some(range);
            fa_range_assertion = Some(assertion);
            fa_equalities.extend(equalities);
        }
    }
    let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
    let (mut builder, mut checker) = start(&snapshot, UnsatEvidenceLevel::Lemma);
    let premise = orbit_root(
        &mut builder,
        &mut checker,
        InputOccurrence::Assertion(fa_range_assertion.unwrap()),
        fa_range.unwrap(),
    );
    let permutation = QfUfOrbitPermutationV1 {
        members: members.map(TermRef::Original).into(),
        transposition: [b, a, c, d].map(TermRef::Original).into(),
        cycle: [d, a, b, c].map(TermRef::Original).into(),
    };
    let block = builder.begin_qf_uf_orbit_block_v1();
    let step = builder.qf_uf_orbit_restriction_v1(
        block,
        0,
        permutation,
        premise,
        TermRef::Original(applications[0]),
        TermRef::Original(b),
        positive_clause(&fa_equalities[..2]),
    );
    accept(&mut checker, step);

    let mut session = Session::new();
    let sort = session.declare_sort("SubsetOrbitU").unwrap();
    let members = ["a", "b", "c"].map(|name| {
        let declaration = session.declare(name, &[], sort).unwrap();
        session.apply(declaration, &[]).unwrap()
    });
    let [a, b, c] = members;
    let y_declaration = session.declare("y", &[], sort).unwrap();
    let y = session.apply(y_declaration, &[]).unwrap();
    let equalities =
        members.map(|member| session.construct(Operator::Equal, &[y, member]).unwrap());
    let pairs = [[0, 1], [0, 2], [1, 2]];
    let mut subset_range = None;
    let mut subset_assertion = None;
    for (position, pair) in pairs.into_iter().enumerate() {
        let range = session
            .construct(Operator::Or, &[equalities[pair[0]], equalities[pair[1]]])
            .unwrap();
        let assertion = session.assert(range, None).unwrap();
        if position == 0 {
            subset_range = Some(range);
            subset_assertion = Some(assertion);
        }
    }
    let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
    let (mut builder, mut checker) = start(&snapshot, UnsatEvidenceLevel::Lemma);
    let premise = orbit_root(
        &mut builder,
        &mut checker,
        InputOccurrence::Assertion(subset_assertion.unwrap()),
        subset_range.unwrap(),
    );
    let permutation = QfUfOrbitPermutationV1 {
        members: members.map(TermRef::Original).into(),
        transposition: [b, a, c].map(TermRef::Original).into(),
        cycle: [c, a, b].map(TermRef::Original).into(),
    };
    let block = builder.begin_qf_uf_orbit_block_v1();
    let step = builder.qf_uf_orbit_restriction_v1(
        block,
        0,
        permutation,
        premise,
        TermRef::Original(y),
        TermRef::Original(a),
        positive_clause(&equalities[..1]),
    );
    accept(&mut checker, step);
}

#[test]
fn qf_uf_orbit_restriction_rejects_wrong_permutation_image() {
    let (_session, snapshot, terms) = orbit_fixture(false, false);
    let (mut builder, mut checker) = start(&snapshot, UnsatEvidenceLevel::Lemma);
    let range = orbit_root(
        &mut builder,
        &mut checker,
        InputOccurrence::Assertion(terms.range_assertion),
        terms.range_x,
    );
    let block = builder.begin_qf_uf_orbit_block_v1();
    let mut permutation = orbit_permutation(terms);
    permutation.transposition[2] = TermRef::Original(terms.b);
    let step = builder.qf_uf_orbit_restriction_v1(
        block,
        0,
        permutation,
        range,
        TermRef::Original(terms.x),
        TermRef::Original(terms.a),
        positive_clause(&[terms.equal_xa]),
    );
    assert_eq!(
        checker.submit(step),
        CertificateOutcome::Rejected(CertificateError::InvalidSymmetryWitness)
    );
}

#[test]
fn qf_uf_orbit_restriction_rejects_non_invariant_assertion() {
    let (_session, snapshot, terms) = orbit_fixture(true, false);
    let (mut builder, mut checker) = start(&snapshot, UnsatEvidenceLevel::Lemma);
    let range = orbit_root(
        &mut builder,
        &mut checker,
        InputOccurrence::Assertion(terms.range_assertion),
        terms.range_x,
    );
    let block = builder.begin_qf_uf_orbit_block_v1();
    let step = builder.qf_uf_orbit_restriction_v1(
        block,
        0,
        orbit_permutation(terms),
        range,
        TermRef::Original(terms.x),
        TermRef::Original(terms.a),
        positive_clause(&[terms.equal_xa]),
    );
    assert_eq!(
        checker.submit(step),
        CertificateOutcome::Rejected(CertificateError::InvalidSymmetryWitness)
    );
}

#[test]
fn qf_uf_orbit_restriction_rejects_clause_and_binding_mutations() {
    let (mut session, snapshot, terms) = orbit_fixture(false, false);
    let (mut builder, mut checker) = start(&snapshot, UnsatEvidenceLevel::Lemma);
    let range = orbit_root(
        &mut builder,
        &mut checker,
        InputOccurrence::Assertion(terms.range_assertion),
        terms.range_x,
    );
    let block = builder.begin_qf_uf_orbit_block_v1();
    let wrong_clause = builder.qf_uf_orbit_restriction_v1(
        block,
        0,
        orbit_permutation(terms),
        range,
        TermRef::Original(terms.x),
        TermRef::Original(terms.a),
        positive_clause(&[terms.equal_xb]),
    );
    assert_eq!(
        checker.submit(wrong_clause),
        CertificateOutcome::Rejected(CertificateError::InvalidSymmetryWitness)
    );

    let changed_snapshot = session
        .prepare_query(&[terms.p, terms.q, terms.p], CheckLimits::default())
        .unwrap();
    let changed_binding = CheckBinding::for_snapshot(&changed_snapshot).unwrap();
    let (mut builder, mut checker) = start(&snapshot, UnsatEvidenceLevel::Lemma);
    let range = orbit_root(
        &mut builder,
        &mut checker,
        InputOccurrence::Assertion(terms.range_assertion),
        terms.range_x,
    );
    let block = builder.begin_qf_uf_orbit_block_v1();
    let mut stale_step = builder.qf_uf_orbit_restriction_v1(
        block,
        0,
        orbit_permutation(terms),
        range,
        TermRef::Original(terms.x),
        TermRef::Original(terms.a),
        positive_clause(&[terms.equal_xa]),
    );
    let CertificateRule::QfUfOrbitRestrictionV1 { restriction, .. } = &mut stale_step.rule else {
        unreachable!()
    };
    restriction.binding = changed_binding;
    assert_eq!(
        checker.submit(stale_step),
        CertificateOutcome::Rejected(CertificateError::BindingMismatch)
    );
}

#[test]
fn qf_uf_orbit_restriction_rejects_state_machine_mutations() {
    let (_session, snapshot, terms) = orbit_fixture(false, false);
    let (mut builder, mut checker) = start(&snapshot, UnsatEvidenceLevel::Lemma);
    let range = orbit_root(
        &mut builder,
        &mut checker,
        InputOccurrence::Assertion(terms.range_assertion),
        terms.range_x,
    );
    let block = builder.begin_qf_uf_orbit_block_v1();
    let skipped = builder.qf_uf_orbit_restriction_v1(
        block,
        1,
        orbit_permutation(terms),
        range,
        TermRef::Original(terms.x),
        TermRef::Original(terms.a),
        positive_clause(&[terms.equal_xa]),
    );
    assert_eq!(
        checker.submit(skipped),
        CertificateOutcome::Rejected(CertificateError::InvalidSymmetryWitness)
    );

    let (_session, snapshot, terms) = orbit_fixture(false, false);
    let (mut builder, mut checker) = start(&snapshot, UnsatEvidenceLevel::Lemma);
    let range = orbit_root(
        &mut builder,
        &mut checker,
        InputOccurrence::Assertion(terms.range_assertion),
        terms.range_x,
    );
    let block = builder.begin_qf_uf_orbit_block_v1();
    let first = builder.qf_uf_orbit_restriction_v1(
        block,
        0,
        orbit_permutation(terms),
        range,
        TermRef::Original(terms.x),
        TermRef::Original(terms.a),
        positive_clause(&[terms.equal_xa]),
    );
    accept(&mut checker, first);
    let replay = builder.qf_uf_orbit_restriction_v1(
        block,
        0,
        orbit_permutation(terms),
        range,
        TermRef::Original(terms.x),
        TermRef::Original(terms.b),
        positive_clause(&[terms.equal_xa, terms.equal_xb]),
    );
    assert_eq!(
        checker.submit(replay),
        CertificateOutcome::Rejected(CertificateError::InvalidSymmetryWitness)
    );

    let (_session, snapshot, terms) = orbit_fixture(false, false);
    let (mut builder, mut checker) = start(&snapshot, UnsatEvidenceLevel::Lemma);
    let range = orbit_root(
        &mut builder,
        &mut checker,
        InputOccurrence::Assertion(terms.range_assertion),
        terms.range_x,
    );
    accept(
        &mut checker,
        builder.step(CertificateRule::Delete {
            steps: vec![range].into_boxed_slice(),
        }),
    );
    let block = builder.begin_qf_uf_orbit_block_v1();
    let deleted = builder.qf_uf_orbit_restriction_v1(
        block,
        0,
        orbit_permutation(terms),
        range,
        TermRef::Original(terms.x),
        TermRef::Original(terms.a),
        positive_clause(&[terms.equal_xa]),
    );
    assert_eq!(
        checker.submit(deleted),
        CertificateOutcome::Rejected(CertificateError::DeletedPremise)
    );
}

#[test]
fn qf_uf_orbit_restriction_rejects_unknown_rule() {
    let (_session, snapshot, terms) = orbit_fixture(false, false);
    let (mut builder, mut checker) = start(&snapshot, UnsatEvidenceLevel::Lemma);
    let range = orbit_root(
        &mut builder,
        &mut checker,
        InputOccurrence::Assertion(terms.range_assertion),
        terms.range_x,
    );
    let block = builder.begin_qf_uf_orbit_block_v1();
    let mut step = builder.qf_uf_orbit_restriction_v1(
        block,
        0,
        orbit_permutation(terms),
        range,
        TermRef::Original(terms.x),
        TermRef::Original(terms.a),
        positive_clause(&[terms.equal_xa]),
    );
    let CertificateRule::QfUfOrbitRestrictionV1 { rule, .. } = &mut step.rule else {
        unreachable!()
    };
    *rule = OrbitRuleId::from_raw(999);
    assert_eq!(
        checker.submit(step),
        CertificateOutcome::Rejected(CertificateError::UnknownOrbitRule)
    );
}

#[test]
fn qf_uf_orbit_restriction_rejects_unsupported_canonical_form() {
    let (_session, snapshot, terms) = orbit_fixture(false, true);
    let (mut builder, mut checker) = start(&snapshot, UnsatEvidenceLevel::Lemma);
    let range = orbit_root(
        &mut builder,
        &mut checker,
        InputOccurrence::Assertion(terms.range_assertion),
        terms.range_x,
    );
    let block = builder.begin_qf_uf_orbit_block_v1();
    let step = builder.qf_uf_orbit_restriction_v1(
        block,
        0,
        orbit_permutation(terms),
        range,
        TermRef::Original(terms.x),
        TermRef::Original(terms.a),
        positive_clause(&[terms.equal_xa]),
    );
    assert_eq!(
        checker.submit(step),
        CertificateOutcome::Rejected(CertificateError::UnsupportedQfUfOrbitCanonicalFormV1)
    );
}

#[test]
fn ordered_rup_chain_accepts_unit_binary_long_and_empty() {
    let (_session, snapshot, terms) = rup_fixture();
    let (mut builder, mut checker, handles) =
        rup_prefix(&snapshot, terms, UnsatEvidenceLevel::Full);

    accept(
        &mut checker,
        builder.rup(
            vec![Literal::negative(AtomRef::Fresh(handles.not_atom))].into_boxed_slice(),
            vec![
                accepted_clause(handles.not_definition, 0),
                accepted_clause(handles.p_root, 0),
            ]
            .into_boxed_slice(),
            ScopeId::FULL,
        ),
    );
    accept(
        &mut checker,
        builder.rup(
            vec![
                Literal::positive(AtomRef::Fresh(handles.not_atom)),
                Literal::negative(AtomRef::Fresh(handles.implies_atom)),
            ]
            .into_boxed_slice(),
            vec![
                accepted_clause(handles.not_definition, 1),
                accepted_clause(handles.implies_definition, 0),
                accepted_clause(handles.negative_q, 0),
            ]
            .into_boxed_slice(),
            ScopeId::FULL,
        ),
    );
    let empty = accept(
        &mut checker,
        builder.rup(
            Box::new([]),
            vec![
                accepted_clause(handles.p_root, 0),
                accepted_clause(handles.negative_p, 0),
            ]
            .into_boxed_slice(),
            ScopeId::FULL,
        ),
    );
    accept(
        &mut checker,
        builder.step(CertificateRule::FinalConflict {
            premise: empty,
            requested: UnsatEvidenceLevel::Full,
        }),
    );
    assert_eq!(checker.certified_level(), Some(UnsatEvidenceLevel::Full));
}

#[test]
fn definitional_clauses_are_individually_addressable_and_deletable() {
    let (_session, snapshot, terms) = rup_fixture();
    let (mut builder, mut checker, handles) =
        rup_prefix(&snapshot, terms, UnsatEvidenceLevel::Full);
    let retained_before = checker.retained_lrat_literals_for_test();
    assert_eq!(checker.retained_raw_literals_for_test(), 0);
    accept(
        &mut checker,
        builder.delete_clauses(vec![accepted_clause(handles.not_definition, 0)].into_boxed_slice()),
    );
    assert_eq!(
        checker.retained_lrat_literals_for_test() + 2,
        retained_before
    );
    accept(
        &mut checker,
        builder.rup(
            vec![Literal::positive(AtomRef::Fresh(handles.not_atom))].into_boxed_slice(),
            vec![
                accepted_clause(handles.not_definition, 1),
                accepted_clause(handles.negative_p, 0),
            ]
            .into_boxed_slice(),
            ScopeId::FULL,
        ),
    );
    assert_eq!(
        checker.submit(builder.rup(
            vec![Literal::negative(AtomRef::Fresh(handles.not_atom))].into_boxed_slice(),
            vec![accepted_clause(handles.not_definition, 0)].into_boxed_slice(),
            ScopeId::FULL,
        )),
        CertificateOutcome::Rejected(CertificateError::RupHintDeleted)
    );
}

fn derived_unit(builder: &mut CertificateBuilder, handles: RupHandles) -> CertificateStep {
    builder.rup(
        vec![Literal::negative(AtomRef::Fresh(handles.not_atom))].into_boxed_slice(),
        vec![
            accepted_clause(handles.not_definition, 0),
            accepted_clause(handles.p_root, 0),
        ]
        .into_boxed_slice(),
        ScopeId::FULL,
    )
}

fn step_deletion(builder: &mut CertificateBuilder, steps: &[AcceptedStepId]) -> CertificateStep {
    builder.step(CertificateRule::Delete {
        steps: steps.to_vec().into_boxed_slice(),
    })
}

#[test]
fn full_scope_steps_without_retained_data_need_no_step_record() {
    const STEPS: usize = 1_000;

    let (_session, snapshot, terms) = rup_fixture();
    let (mut builder, mut checker, handles) =
        rup_prefix(&snapshot, terms, UnsatEvidenceLevel::Full);
    let live = checker.live_step_count();
    let records = checker.retained_step_record_count();
    let steps: Vec<_> = (0..STEPS)
        .map(|_| accept(&mut checker, derived_unit(&mut builder, handles)))
        .collect();
    assert_eq!(checker.live_step_count(), live + STEPS);
    assert_eq!(checker.peak_live_step_count(), live + STEPS);
    accept(
        &mut checker,
        step_deletion(&mut builder, &[steps[1], steps[STEPS - 1]]),
    );
    accept(&mut checker, derived_unit(&mut builder, handles));
    assert_eq!(checker.live_step_count(), live + STEPS - 1);
    assert_eq!(checker.peak_live_step_count(), live + STEPS);
    assert_eq!(checker.retained_step_record_count(), records);
}

#[test]
fn steps_without_retained_data_keep_step_premise_and_deletion_rules() {
    type Attempt<'a> =
        &'a dyn Fn(&mut CertificateBuilder, &[AcceptedStepId], RupHandles) -> CertificateStep;

    let (_session, snapshot, terms) = rup_fixture();
    let outcome = |attempt: Attempt<'_>| {
        let (mut builder, mut checker, handles) =
            rup_prefix(&snapshot, terms, UnsatEvidenceLevel::Full);
        let steps: Vec<_> = (0..4)
            .map(|_| accept(&mut checker, derived_unit(&mut builder, handles)))
            .collect();
        accept(
            &mut checker,
            builder.delete_clauses(vec![accepted_clause(steps[1], 0)].into_boxed_slice()),
        );
        accept(&mut checker, step_deletion(&mut builder, &[steps[2]]));
        checker.submit(attempt(&mut builder, &steps, handles))
    };
    let eliminate = |builder: &mut CertificateBuilder, premise| {
        builder.step(CertificateRule::ConjunctElimination {
            premise,
            path: Box::new([0]),
            term: TermRef::Original(terms.p),
        })
    };
    let refute = |builder: &mut CertificateBuilder, unit, handles: RupHandles| {
        builder.rup(
            Box::new([]),
            vec![
                accepted_clause(unit, 0),
                accepted_clause(handles.not_definition, 1),
                accepted_clause(handles.negative_p, 0),
            ]
            .into_boxed_slice(),
            ScopeId::FULL,
        )
    };
    for live in [0, 1] {
        assert_eq!(
            outcome(&|builder, steps, _| eliminate(builder, steps[live])),
            CertificateOutcome::Rejected(CertificateError::InvalidConjunctElimination)
        );
    }
    assert_eq!(
        outcome(&|builder, steps, _| eliminate(builder, steps[2])),
        CertificateOutcome::Rejected(CertificateError::DeletedPremise)
    );
    assert_eq!(
        outcome(&|builder, steps, _| step_deletion(builder, &[steps[2]])),
        CertificateOutcome::Rejected(CertificateError::DeletedPremise)
    );
    assert_eq!(
        outcome(&|builder, steps, _| step_deletion(builder, &[steps[0], steps[2]])),
        CertificateOutcome::Rejected(CertificateError::DeletedPremise)
    );
    assert_eq!(
        outcome(&|builder, steps, _| step_deletion(builder, &[steps[3], steps[3]])),
        CertificateOutcome::Rejected(CertificateError::DuplicateDeletion)
    );
    assert!(matches!(
        outcome(&|builder, steps, _| step_deletion(builder, &[steps[0], steps[1], steps[3]])),
        CertificateOutcome::Accepted(_)
    ));
    assert!(matches!(
        outcome(&|builder, steps, handles| refute(builder, steps[0], handles)),
        CertificateOutcome::Accepted(_)
    ));
    for removed in [1, 2] {
        assert_eq!(
            outcome(&|builder, steps, handles| refute(builder, steps[removed], handles)),
            CertificateOutcome::Rejected(CertificateError::RupHintDeleted)
        );
    }

    let (mut builder, mut checker, handles) =
        rup_prefix(&snapshot, terms, UnsatEvidenceLevel::Full);
    let live = checker.live_step_count();
    let steps: Vec<_> = (0..4)
        .map(|_| accept(&mut checker, derived_unit(&mut builder, handles)))
        .collect();
    accept(
        &mut checker,
        builder.delete_clauses(vec![accepted_clause(steps[1], 0)].into_boxed_slice()),
    );
    assert_eq!(checker.live_step_count(), live + 4);
    accept(
        &mut checker,
        step_deletion(&mut builder, &[steps[1], steps[2]]),
    );
    assert_eq!(checker.live_step_count(), live + 2);
    accept(
        &mut checker,
        step_deletion(&mut builder, &[steps[0], steps[3]]),
    );
    assert_eq!(checker.live_step_count(), live);
}

#[test]
fn accepted_rup_clause_is_packed_once() {
    let (_session, snapshot, terms) = rup_fixture();
    let (mut builder, mut checker, handles) =
        rup_prefix(&snapshot, terms, UnsatEvidenceLevel::Full);
    let retained = checker.retained_lrat_literals_for_test();
    let wide = accept(
        &mut checker,
        builder.rup(
            vec![
                Literal::negative(AtomRef::Fresh(handles.not_atom)),
                Literal::negative(AtomRef::Fresh(handles.implies_atom)),
                Literal::positive(AtomRef::Term(TermRef::Original(terms.q))),
            ]
            .into_boxed_slice(),
            vec![
                accepted_clause(handles.not_definition, 0),
                accepted_clause(handles.p_root, 0),
            ]
            .into_boxed_slice(),
            ScopeId::FULL,
        ),
    );
    let work = checker.last_rup_work_for_test();
    assert_eq!(work.candidate_literal_visits, 3);
    assert_eq!(work.packed_literals, 3);
    assert_eq!(checker.retained_lrat_literals_for_test(), retained + 3);
    accept(
        &mut checker,
        builder.rup(
            vec![Literal::negative(AtomRef::Fresh(handles.implies_atom))].into_boxed_slice(),
            vec![
                accepted_clause(handles.negative_q, 0),
                accepted_clause(wide, 0),
                accepted_clause(handles.not_definition, 1),
                accepted_clause(handles.negative_p, 0),
            ]
            .into_boxed_slice(),
            ScopeId::FULL,
        ),
    );
    assert_eq!(checker.last_rup_work_for_test().packed_literals, 1);
    assert_eq!(checker.retained_lrat_literals_for_test(), retained + 4);
    assert_eq!(
        checker.submit(
            builder.rup(
                vec![
                    Literal::negative(AtomRef::Fresh(handles.implies_atom)),
                    Literal::negative(AtomRef::Fresh(handles.implies_atom)),
                ]
                .into_boxed_slice(),
                vec![accepted_clause(wide, 0)].into_boxed_slice(),
                ScopeId::FULL,
            )
        ),
        CertificateOutcome::Rejected(CertificateError::RupDuplicateLiteral)
    );
}

#[test]
fn distinct_root_hint_scope_validation_scales_linearly() {
    let measurements = [1_000, 10_000, 100_000].map(|hints| {
        let work = root_hint_chain_work(hints);
        let input_units = u64::try_from(2 * (hints + 1)).unwrap();
        assert_eq!(work.scope_queries, u64::try_from(hints + 1).unwrap());
        assert!(work.total() <= 3 * input_units);
        eprintln!(
            "ordered RUP scope scaling: hints={hints} work={}",
            work.total()
        );
        work.total()
    });
    for pair in measurements.windows(2) {
        assert!(pair[1] >= pair[0] * 9);
        assert!(pair[1] <= pair[0] * 11);
    }
}

fn root_hint_chain_work(hint_count: usize) -> RupWork {
    let mut session = Session::new();
    let sort = session.declare_sort("RupScaling").unwrap();
    let base_declaration = session.declare("rup-scaling-base", &[], sort).unwrap();
    let next_declaration = session.declare("rup-scaling-next", &[sort], sort).unwrap();
    let predicate_declaration = session
        .declare("rup-scaling-p", &[sort], session.bool_sort())
        .unwrap();
    let mut argument = session.apply(base_declaration, &[]).unwrap();
    let mut terms = Vec::with_capacity(hint_count);
    while terms.len() < hint_count {
        terms.push(session.apply(predicate_declaration, &[argument]).unwrap());
        argument = session.apply(next_declaration, &[argument]).unwrap();
    }
    let p = terms[0];
    let not_p = session.construct(Operator::Not, &[p]).unwrap();
    let assertions = terms
        .iter()
        .copied()
        .map(|term| session.assert(term, None).unwrap())
        .collect::<Vec<_>>();
    let not_p_assertion = session.assert(not_p, None).unwrap();
    let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
    let (mut builder, mut checker) = start(&snapshot, UnsatEvidenceLevel::Full);
    let mut roots = Vec::with_capacity(hint_count);
    for (&assertion, &term) in assertions.iter().zip(&terms) {
        roots.push(accept(
            &mut checker,
            builder.step(CertificateRule::OriginalRoot {
                occurrence: InputOccurrence::Assertion(assertion),
                term: TermRef::Original(term),
            }),
        ));
    }
    let not_p_root = accept(
        &mut checker,
        builder.step(CertificateRule::OriginalRoot {
            occurrence: InputOccurrence::Assertion(not_p_assertion),
            term: TermRef::Original(not_p),
        }),
    );
    let negative_p = negative_boolean_lemma(
        &mut builder,
        &mut checker,
        p,
        not_p,
        not_p_root,
        ScopeId::FULL,
    );
    let hints = roots
        .into_iter()
        .chain(std::iter::once(negative_p))
        .map(|premise| accepted_clause(premise, 0))
        .collect::<Vec<_>>()
        .into_boxed_slice();
    accept(
        &mut checker,
        builder.rup(Box::new([]), hints, ScopeId::FULL),
    );
    checker.last_rup_work_for_test()
}

#[test]
fn ordered_rup_rejects_nonunit_satisfied_reordered_wrong_and_post_conflict_chains() {
    let (_session, snapshot, terms) = rup_fixture();
    let (mut builder, mut checker, handles) =
        rup_prefix(&snapshot, terms, UnsatEvidenceLevel::Full);
    assert_eq!(
        checker.submit(builder.rup(
            vec![Literal::negative(AtomRef::Term(TermRef::Original(terms.p)))].into_boxed_slice(),
            vec![accepted_clause(handles.implies_definition, 0)].into_boxed_slice(),
            ScopeId::FULL,
        )),
        CertificateOutcome::Rejected(CertificateError::RupHintNotUnit { position: 0 })
    );

    let (mut builder, mut checker, handles) =
        rup_prefix(&snapshot, terms, UnsatEvidenceLevel::Full);
    assert_eq!(
        checker.submit(builder.rup(
            vec![Literal::negative(AtomRef::Term(TermRef::Original(terms.p)))].into_boxed_slice(),
            vec![accepted_clause(handles.p_root, 0)].into_boxed_slice(),
            ScopeId::FULL,
        )),
        CertificateOutcome::Rejected(CertificateError::RupHintSatisfied { position: 0 })
    );

    let (mut builder, mut checker, handles) =
        rup_prefix(&snapshot, terms, UnsatEvidenceLevel::Full);
    let long_candidate = vec![
        Literal::positive(AtomRef::Fresh(handles.not_atom)),
        Literal::negative(AtomRef::Fresh(handles.implies_atom)),
    ]
    .into_boxed_slice();
    assert_eq!(
        checker.submit(
            builder.rup(
                long_candidate,
                vec![
                    accepted_clause(handles.implies_definition, 0),
                    accepted_clause(handles.not_definition, 1),
                    accepted_clause(handles.negative_q, 0),
                ]
                .into_boxed_slice(),
                ScopeId::FULL,
            )
        ),
        CertificateOutcome::Rejected(CertificateError::RupChainReordered { position: 0 })
    );

    let (mut builder, mut checker, handles) =
        rup_prefix(&snapshot, terms, UnsatEvidenceLevel::Full);
    assert_eq!(
        checker.submit(
            builder.rup(
                vec![
                    Literal::positive(AtomRef::Fresh(handles.not_atom)),
                    Literal::positive(AtomRef::Fresh(handles.implies_atom)),
                ]
                .into_boxed_slice(),
                vec![
                    accepted_clause(handles.not_definition, 1),
                    accepted_clause(handles.implies_definition, 0),
                    accepted_clause(handles.negative_q, 0),
                ]
                .into_boxed_slice(),
                ScopeId::FULL,
            )
        ),
        CertificateOutcome::Rejected(CertificateError::RupHintSatisfied { position: 1 })
    );

    let (mut builder, mut checker, handles) =
        rup_prefix(&snapshot, terms, UnsatEvidenceLevel::Full);
    assert_eq!(
        checker.submit(builder.rup(
            vec![Literal::positive(AtomRef::Fresh(handles.not_atom))].into_boxed_slice(),
            vec![accepted_clause(handles.not_definition, 1)].into_boxed_slice(),
            ScopeId::FULL,
        )),
        CertificateOutcome::Rejected(CertificateError::RupConflictExpected)
    );

    let (mut builder, mut checker, handles) =
        rup_prefix(&snapshot, terms, UnsatEvidenceLevel::Full);
    assert_eq!(
        checker.submit(
            builder.rup(
                Box::new([]),
                vec![
                    accepted_clause(handles.p_root, 0),
                    accepted_clause(handles.negative_p, 0),
                    accepted_clause(handles.q_root, 0),
                ]
                .into_boxed_slice(),
                ScopeId::FULL,
            )
        ),
        CertificateOutcome::Rejected(CertificateError::RupConflictBeforeEnd { position: 1 })
    );
}

#[test]
fn rup_rejects_missing_deleted_stale_duplicate_and_forward_hint_ids() {
    let (_session, snapshot, terms) = rup_fixture();
    let (mut builder, mut checker, handles) =
        rup_prefix(&snapshot, terms, UnsatEvidenceLevel::Full);
    assert_eq!(
        checker.submit(builder.rup(
            Box::new([]),
            vec![accepted_clause(handles.p_root, 1)].into_boxed_slice(),
            ScopeId::FULL,
        )),
        CertificateOutcome::Rejected(CertificateError::RupHintMissing)
    );

    let (mut builder, mut checker, handles) =
        rup_prefix(&snapshot, terms, UnsatEvidenceLevel::Full);
    accept(
        &mut checker,
        builder.delete_clauses(vec![accepted_clause(handles.not_definition, 0)].into_boxed_slice()),
    );
    assert_eq!(
        checker.submit(builder.rup(
            Box::new([]),
            vec![accepted_clause(handles.not_definition, 0)].into_boxed_slice(),
            ScopeId::FULL,
        )),
        CertificateOutcome::Rejected(CertificateError::RupHintDeleted)
    );

    let (mut builder, mut checker, handles) =
        rup_prefix(&snapshot, terms, UnsatEvidenceLevel::Full);
    accept(
        &mut checker,
        builder.step(CertificateRule::Delete {
            steps: vec![handles.not_definition].into_boxed_slice(),
        }),
    );
    assert_eq!(
        checker.submit(builder.rup(
            Box::new([]),
            vec![accepted_clause(handles.not_definition, 1)].into_boxed_slice(),
            ScopeId::FULL,
        )),
        CertificateOutcome::Rejected(CertificateError::RupHintDeleted)
    );

    let (mut first_builder, mut first_checker, first_handles) =
        rup_prefix(&snapshot, terms, UnsatEvidenceLevel::Full);
    let foreign = accepted_clause(first_handles.p_root, 0);
    let _ = (&mut first_builder, &mut first_checker);
    let (mut builder, mut checker, _) = rup_prefix(&snapshot, terms, UnsatEvidenceLevel::Full);
    assert_eq!(
        checker.submit(builder.rup(
            Box::new([]),
            vec![foreign].into_boxed_slice(),
            ScopeId::FULL,
        )),
        CertificateOutcome::Rejected(CertificateError::RupHintStale)
    );

    let (mut builder, mut checker, handles) =
        rup_prefix(&snapshot, terms, UnsatEvidenceLevel::Full);
    assert_eq!(
        checker.submit(
            builder.rup(
                Box::new([]),
                vec![
                    accepted_clause(handles.p_root, 0),
                    accepted_clause(handles.p_root, 0),
                ]
                .into_boxed_slice(),
                ScopeId::FULL,
            )
        ),
        CertificateOutcome::Rejected(CertificateError::RupHintDuplicate)
    );

    let (mut builder, mut checker, _) = rup_prefix(&snapshot, terms, UnsatEvidenceLevel::Full);
    let future = checker.future_handle_for_test();
    assert_eq!(
        checker.submit(builder.rup(
            Box::new([]),
            vec![accepted_clause(future, 0)].into_boxed_slice(),
            ScopeId::FULL,
        )),
        CertificateOutcome::Rejected(CertificateError::ForwardPremise)
    );
}

#[test]
fn rup_rejects_noncanonical_and_unfinished_empty_clauses() {
    let (_session, snapshot, terms) = rup_fixture();
    let (mut builder, mut checker, handles) =
        rup_prefix(&snapshot, terms, UnsatEvidenceLevel::Full);
    assert_eq!(
        checker.submit(
            builder.rup(
                vec![
                    Literal::positive(AtomRef::Term(TermRef::Original(terms.p))),
                    Literal::positive(AtomRef::Term(TermRef::Original(terms.p))),
                ]
                .into_boxed_slice(),
                vec![accepted_clause(handles.p_root, 0)].into_boxed_slice(),
                ScopeId::FULL,
            )
        ),
        CertificateOutcome::Rejected(CertificateError::RupDuplicateLiteral)
    );

    let (mut builder, mut checker, handles) =
        rup_prefix(&snapshot, terms, UnsatEvidenceLevel::Full);
    assert_eq!(
        checker.submit(
            builder.rup(
                vec![
                    Literal::positive(AtomRef::Term(TermRef::Original(terms.p))),
                    Literal::negative(AtomRef::Term(TermRef::Original(terms.p))),
                ]
                .into_boxed_slice(),
                vec![accepted_clause(handles.p_root, 0)].into_boxed_slice(),
                ScopeId::FULL,
            )
        ),
        CertificateOutcome::Rejected(CertificateError::RupTautologicalClause)
    );

    let (mut builder, mut checker, handles) =
        rup_prefix(&snapshot, terms, UnsatEvidenceLevel::Full);
    assert_eq!(
        checker.submit(builder.rup(
            Box::new([]),
            vec![accepted_clause(handles.p_root, 0)].into_boxed_slice(),
            ScopeId::FULL,
        )),
        CertificateOutcome::Rejected(CertificateError::RupEmptyClauseRequiresConflict)
    );
}

#[test]
fn rup_hints_require_compatible_scopes_and_accept_exact_narrow_support() {
    let (_session, snapshot, terms) = rup_fixture();
    let (mut builder, mut checker) = start(&snapshot, UnsatEvidenceLevel::Full);
    let (scope, scope_step) = builder.guarded_scope(
        vec![terms.p_assertion, terms.not_p_assertion].into_boxed_slice(),
        Box::new([]),
    );
    accept(&mut checker, scope_step);
    let p_root = accept(
        &mut checker,
        builder.step(CertificateRule::OriginalRoot {
            occurrence: InputOccurrence::Assertion(terms.p_assertion),
            term: TermRef::Original(terms.p),
        }),
    );
    let not_p_root = accept(
        &mut checker,
        builder.step(CertificateRule::OriginalRoot {
            occurrence: InputOccurrence::Assertion(terms.not_p_assertion),
            term: TermRef::Original(terms.not_p),
        }),
    );
    let negative_p = negative_boolean_lemma(
        &mut builder,
        &mut checker,
        terms.p,
        terms.not_p,
        not_p_root,
        scope,
    );
    let empty = accept(
        &mut checker,
        builder.rup(
            Box::new([]),
            vec![accepted_clause(p_root, 0), accepted_clause(negative_p, 0)].into_boxed_slice(),
            scope,
        ),
    );
    accept(
        &mut checker,
        builder.step(CertificateRule::FinalConflict {
            premise: empty,
            requested: UnsatEvidenceLevel::Full,
        }),
    );

    let (mut builder, mut checker, handles) =
        rup_prefix(&snapshot, terms, UnsatEvidenceLevel::Full);
    let (scope, scope_step) = builder.guarded_scope(
        vec![terms.p_assertion, terms.not_p_assertion].into_boxed_slice(),
        Box::new([]),
    );
    accept(&mut checker, scope_step);
    assert_eq!(
        checker.submit(builder.rup(
            vec![Literal::negative(AtomRef::Fresh(handles.not_atom))].into_boxed_slice(),
            vec![accepted_clause(handles.not_definition, 0)].into_boxed_slice(),
            scope,
        )),
        CertificateOutcome::Rejected(CertificateError::RupHintScopeMismatch)
    );

    let (mut builder, mut checker) = start(&snapshot, UnsatEvidenceLevel::Full);
    let (scope, scope_step) =
        builder.guarded_scope(vec![terms.not_p_assertion].into_boxed_slice(), Box::new([]));
    let scope_step = accept(&mut checker, scope_step);
    let not_p_root = accept(
        &mut checker,
        builder.step(CertificateRule::OriginalRoot {
            occurrence: InputOccurrence::Assertion(terms.not_p_assertion),
            term: TermRef::Original(terms.not_p),
        }),
    );
    let negative_p = negative_boolean_lemma(
        &mut builder,
        &mut checker,
        terms.p,
        terms.not_p,
        not_p_root,
        scope,
    );
    accept(
        &mut checker,
        builder.step(CertificateRule::Delete {
            steps: vec![scope_step].into_boxed_slice(),
        }),
    );
    assert_eq!(
        checker.submit(builder.rup(
            Box::new([]),
            vec![accepted_clause(negative_p, 0)].into_boxed_slice(),
            ScopeId::FULL,
        )),
        CertificateOutcome::Rejected(CertificateError::RupHintScopeMismatch)
    );
}

#[test]
fn consumed_lemma_steps_preserve_roots_introductions_and_final_conflict() {
    let (mut session, _, terms) = fixture();
    let inner = session
        .construct(Operator::And, &[terms.not_q, terms.p])
        .unwrap();
    let outer = session.construct(Operator::And, &[inner, terms.q]).unwrap();
    let assertion = session.assert(outer, None).unwrap();
    let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
    let mut builder = CertificateBuilder::new(&snapshot).unwrap();
    let mut checker = CertificateChecker::new_lemma(&snapshot, builder.binding().clone()).unwrap();
    let root = accept(
        &mut checker,
        builder.step(CertificateRule::OriginalRoot {
            occurrence: InputOccurrence::Assertion(assertion),
            term: TermRef::Original(outer),
        }),
    );
    let (scope, step) = builder.guarded_scope(Box::new([terms.q_assertion]), Box::new([]));
    accept(&mut checker, step);
    let (fresh, step) = builder.fresh_term(
        snapshot.bool_sort(),
        Operator::BoolConst(true),
        Box::new([]),
    );
    accept(&mut checker, step);
    let (atom, step) = builder.definitional_cnf_with(
        TermRef::Fresh(fresh),
        DefinitionDirection::Both,
        scope,
        |atom| Box::new([Box::new([Literal::positive(AtomRef::Fresh(atom))])]),
    );
    accept(&mut checker, step);
    let live = checker.live_step_count();
    for _ in 0..10_000 {
        for step in [
            boolean_negation_lemma(&mut builder, terms.q, terms.not_q, ScopeId::FULL),
            builder.trusted_learned_clause(
                vec![Literal::positive(AtomRef::Fresh(atom)); 256].into_boxed_slice(),
                scope,
            ),
        ] {
            let expected = step.id;
            let CertificateOutcome::Accepted(handle) = checker.submit_consumed(step) else {
                panic!("consumed admission rejected");
            };
            assert_eq!(handle.step(), expected);
            assert_eq!(checker.emitted_step_count(), expected.index() + 1);
            assert_eq!(checker.live_step_count(), live);
            assert_eq!(checker.retained_raw_literals_for_test(), 0);
        }
    }
    assert_eq!(checker.peak_live_step_count(), live);
    let derived = accept(
        &mut checker,
        builder.step(CertificateRule::ConjunctElimination {
            premise: root,
            path: Box::new([0]),
            term: TermRef::Original(inner),
        }),
    );
    accept(
        &mut checker,
        builder.step(CertificateRule::ConjunctElimination {
            premise: derived,
            path: Box::new([0]),
            term: TermRef::Original(terms.not_q),
        }),
    );
    let conflict = accept(
        &mut checker,
        builder.trusted_learned_clause(Box::new([]), scope),
    );
    accept(
        &mut checker,
        builder.step(CertificateRule::FinalConflict {
            premise: conflict,
            requested: UnsatEvidenceLevel::Lemma,
        }),
    );
    assert_eq!(checker.certified_level(), Some(UnsatEvidenceLevel::Lemma));
}

#[test]
fn consumed_lemma_handles_reject_retired_deleted_foreign_and_forward_premises() {
    let (mut session, _, terms) = fixture();
    let conjunction = session
        .construct(Operator::And, &[terms.not_q, terms.p])
        .unwrap();
    let assertion = session.assert(conjunction, None).unwrap();
    let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
    for mutation in 0..4 {
        let mut builder = CertificateBuilder::new(&snapshot).unwrap();
        let mut checker =
            CertificateChecker::new_lemma(&snapshot, builder.binding().clone()).unwrap();
        accept(
            &mut checker,
            builder.step(CertificateRule::OriginalRoot {
                occurrence: InputOccurrence::Assertion(assertion),
                term: TermRef::Original(conjunction),
            }),
        );
        let step = boolean_negation_lemma(&mut builder, terms.q, terms.not_q, ScopeId::FULL);
        let (premise, error) = match mutation {
            0 => {
                let CertificateOutcome::Accepted(handle) = checker.submit_consumed(step) else {
                    panic!("consumed admission rejected");
                };
                (handle, CertificateError::DeletedPremise)
            }
            1 => {
                let handle = accept(&mut checker, step);
                accept(
                    &mut checker,
                    builder.step(CertificateRule::Delete {
                        steps: Box::new([handle]),
                    }),
                );
                (handle, CertificateError::DeletedPremise)
            }
            2 => {
                let mut alien =
                    CertificateChecker::new_lemma(&snapshot, builder.binding().clone()).unwrap();
                let mut alien_builder = CertificateBuilder::new(&snapshot).unwrap();
                let handle = accept(
                    &mut alien,
                    alien_builder.trusted_learned_clause(Box::new([]), ScopeId::FULL),
                );
                accept(&mut checker, step);
                (handle, CertificateError::CrossStreamPremise)
            }
            _ => {
                accept(&mut checker, step);
                (
                    checker.future_handle_for_test(),
                    CertificateError::ForwardPremise,
                )
            }
        };
        assert_eq!(
            checker.submit(builder.step(CertificateRule::ConjunctElimination {
                premise,
                path: Box::new([0]),
                term: TermRef::Original(terms.not_q),
            })),
            CertificateOutcome::Rejected(error),
        );
        assert_eq!(checker.certified_level(), None);
    }
    let mut builder = CertificateBuilder::new(&snapshot).unwrap();
    let mut checker = CertificateChecker::new_lemma(&snapshot, builder.binding().clone()).unwrap();
    let CertificateOutcome::Accepted(retired) =
        checker.submit_consumed(builder.trusted_learned_clause(Box::new([]), ScopeId::FULL))
    else {
        panic!("consumed empty clause rejected");
    };
    assert_eq!(
        checker.submit(builder.step(CertificateRule::FinalConflict {
            premise: retired,
            requested: UnsatEvidenceLevel::Lemma
        })),
        CertificateOutcome::Rejected(CertificateError::DeletedPremise),
    );
}

#[test]
fn consumed_lemma_admissions_reject_invalid_scope_body_and_retention_kind() {
    let (_session, snapshot, terms) = fixture();
    for mutation in 0..5 {
        let mut builder = CertificateBuilder::new(&snapshot).unwrap();
        let mut checker = if mutation == 4 {
            CertificateChecker::new(
                &snapshot,
                builder.binding().clone(),
                UnsatEvidenceLevel::Full,
            )
            .unwrap()
        } else {
            CertificateChecker::new_lemma(&snapshot, builder.binding().clone()).unwrap()
        };
        let (scope, step) = builder.guarded_scope(Box::new([]), Box::new([]));
        let scope_handle = accept(&mut checker, step);
        let (step, error) = match mutation {
            0 => {
                accept(
                    &mut checker,
                    builder.step(CertificateRule::Delete {
                        steps: Box::new([scope_handle]),
                    }),
                );
                (
                    builder.trusted_learned_clause(Box::new([]), scope),
                    CertificateError::AlienScope,
                )
            }
            1 => (
                builder.trusted_learned_clause(
                    Box::new([Literal::positive(AtomRef::Fresh(FreshAtomId::new(0)))]),
                    scope,
                ),
                CertificateError::InvalidTrustedLearnedClause,
            ),
            2 => (
                builder.theory_lemma(
                    Box::new([Literal::negative(AtomRef::Term(TermRef::Original(terms.q)))]),
                    TheoryPayload::QfUfOrderedConflict {
                        literals: Box::new([QfUfNode::Term(TermRef::Original(terms.q))]),
                        steps: Box::new([]),
                    },
                    ScopeId::FULL,
                ),
                CertificateError::InvalidQfUfWitness,
            ),
            3 => (
                builder.step(CertificateRule::OriginalRoot {
                    occurrence: InputOccurrence::Assertion(terms.p_assertion),
                    term: TermRef::Original(terms.p),
                }),
                CertificateError::EvidenceLevelMismatch,
            ),
            _ => (
                builder.trusted_learned_clause(Box::new([]), scope),
                CertificateError::EvidenceLevelMismatch,
            ),
        };
        assert_eq!(
            checker.submit_consumed(step),
            CertificateOutcome::Rejected(error)
        );
        assert_eq!(checker.certified_level(), None);
    }
}

#[test]
fn learned_clause_sort_lookup_preserves_term_identity_sort_and_deletion_checks() {
    let (mut session, snapshot, terms) = fixture();
    let (_alien_session, _alien_snapshot, alien_terms) = fixture();
    let uncaptured = session.construct(Operator::Not, &[terms.p]).unwrap();
    let original = snapshot.term(terms.equal_ab).unwrap().arguments[0];
    let data = snapshot.term(original).unwrap();
    for retain in [false, true] {
        for mutation in 0..8 {
            let mut builder = CertificateBuilder::new(&snapshot).unwrap();
            let mut checker =
                CertificateChecker::new_lemma(&snapshot, builder.binding().clone()).unwrap();
            let (boolean, step) = builder.fresh_term(
                snapshot.bool_sort(),
                Operator::BoolConst(true),
                Box::new([]),
            );
            let boolean_handle = accept(&mut checker, step);
            let (nonboolean, step) = builder.fresh_term(data.sort, data.operator, Box::new([]));
            accept(&mut checker, step);
            if mutation == 6 {
                accept(
                    &mut checker,
                    builder.step(CertificateRule::Delete {
                        steps: Box::new([boolean_handle]),
                    }),
                );
            }
            let term = match mutation {
                0 => TermRef::Original(terms.p),
                1 | 6 => TermRef::Fresh(boolean),
                2 => TermRef::Original(original),
                3 => TermRef::Fresh(nonboolean),
                4 => TermRef::Original(alien_terms.p),
                5 => TermRef::Fresh(FreshTermId::new(u32::MAX)),
                _ => TermRef::Original(uncaptured),
            };
            let step = builder.trusted_learned_clause(
                Box::new([Literal::positive(AtomRef::Term(term))]),
                ScopeId::FULL,
            );
            let outcome = if retain {
                checker.submit(step)
            } else {
                checker.submit_consumed(step)
            };
            if mutation < 2 {
                assert!(matches!(outcome, CertificateOutcome::Accepted(_)));
            } else {
                assert_eq!(
                    outcome,
                    CertificateOutcome::Rejected(CertificateError::InvalidTrustedLearnedClause)
                );
            }
        }
    }
}

#[test]
fn trusted_learned_clauses_and_all_roots_fixture_are_lemma_only() {
    let (_session, snapshot, _terms) = fixture();
    let (mut builder, mut checker) = start(&snapshot, UnsatEvidenceLevel::Lemma);
    let roots = accept_all_roots(&snapshot, &mut builder, &mut checker);
    let learned = accept(
        &mut checker,
        builder.step(CertificateRule::LearnedLrat {
            clause: Box::new([]),
            hints: roots
                .iter()
                .copied()
                .map(|premise| LratHint { premise })
                .collect::<Vec<_>>()
                .into_boxed_slice(),
            scope: ScopeId::FULL,
        }),
    );
    accept(
        &mut checker,
        builder.step(CertificateRule::FinalConflict {
            premise: learned,
            requested: UnsatEvidenceLevel::Lemma,
        }),
    );

    let (mut builder, mut checker) = start(&snapshot, UnsatEvidenceLevel::Full);
    let roots = accept_all_roots(&snapshot, &mut builder, &mut checker);
    assert_eq!(
        checker.submit(
            builder.step(CertificateRule::LearnedLrat {
                clause: Box::new([]),
                hints: roots
                    .into_iter()
                    .map(|premise| LratHint { premise })
                    .collect::<Vec<_>>()
                    .into_boxed_slice(),
                scope: ScopeId::FULL,
            })
        ),
        CertificateOutcome::Rejected(CertificateError::TrustedLearnedClauseAtFull)
    );

    let (mut builder, mut checker) = start(&snapshot, UnsatEvidenceLevel::Full);
    assert_eq!(
        checker.submit(builder.trusted_learned_clause(Box::new([]), ScopeId::FULL)),
        CertificateOutcome::Rejected(CertificateError::TrustedLearnedClauseAtFull)
    );
}

#[test]
fn final_conflict_requires_one_live_accepted_same_check_premise() {
    let (_session, snapshot, terms) = fixture();
    let (mut builder, mut checker) = start(&snapshot, UnsatEvidenceLevel::Lemma);
    let root = accept(
        &mut checker,
        builder.step(CertificateRule::OriginalRoot {
            occurrence: InputOccurrence::Assertion(terms.equality_assertion),
            term: TermRef::Original(terms.equal_ab),
        }),
    );
    assert_eq!(
        checker.submit(builder.step(CertificateRule::FinalConflict {
            premise: root,
            requested: UnsatEvidenceLevel::Lemma,
        })),
        CertificateOutcome::Rejected(CertificateError::FinalConflictExpected)
    );
}

#[test]
fn one_rejection_poisons_the_remaining_stream() {
    let (_session, snapshot, terms) = fixture();
    let (mut builder, mut checker) = start(&snapshot, UnsatEvidenceLevel::Lemma);
    assert_eq!(
        checker.submit(builder.step(CertificateRule::OriginalRoot {
            occurrence: InputOccurrence::Assertion(terms.equality_assertion),
            term: TermRef::Original(terms.not_equal_fa_fb),
        })),
        CertificateOutcome::Rejected(CertificateError::InvalidOriginalRoot)
    );
    assert_eq!(
        checker.submit(builder.step(CertificateRule::OriginalRoot {
            occurrence: InputOccurrence::Assertion(terms.equality_assertion),
            term: TermRef::Original(terms.equal_ab),
        })),
        CertificateOutcome::Rejected(CertificateError::StreamPoisoned)
    );
}

/// Modules that decide queries or evaluate models. Certifier product code may name one only
/// through a listed [`CROSSINGS`] entry.
const SOLVER_MODULES: [&str; 7] = [
    "engine",
    "session",
    "model_eval",
    "original_proof_check",
    "proof_root",
    "theory_check",
    "encoding_check",
];

/// Test-only files that the `tests.rs` suffix does not identify.
const TEST_SUPPORT: [&str; 3] = [
    "dt_eval_test_support.rs",
    "quantified_eval/corpus_reader.rs",
    "quantified_eval/reference_reader.rs",
];

/// Every place where certifier product code reaches solver code: file, symbol, and why it is there.
const CROSSINGS: [(&str, &str, &str); 16] = [
    (
        "finite_domain_bv.rs",
        "session::CheckedQuantifiedBvGround",
        "Solves the lowered query; the certified receipt is matched to its capture.",
    ),
    (
        "finite_domain_bv.rs",
        "session::Session",
        "Builds the private lowered query.",
    ),
    (
        "fp/finite/abstraction.rs",
        "session.check",
        "Solves the bit-vector projection; UNSAT counts on the session's evidence level, SAT is judged.",
    ),
    (
        "fp/finite/abstraction.rs",
        "session::CheckStatus",
        "The answer of that projection check.",
    ),
    (
        "fp/finite/abstraction.rs",
        "session::Session",
        "Builds the bit-vector projection.",
    ),
    (
        "fp/finite/abstraction/exact.rs",
        "engine::fp::blast::Blast",
        "Shares the engine's floating-point circuits; no run-time check repeats them.",
    ),
    (
        "fp/finite/abstraction/exact.rs",
        "engine::fp::blast::Id",
        "A node of those shared circuits.",
    ),
    (
        "quantified_eval/bit_vector.rs",
        "engine::bv_query::MAX_BV_WIDTH",
        "A width constant.",
    ),
    (
        "quantified_eval/bit_vector/symbolic.rs",
        "engine::quantified::bit_vector::refute",
        "Refutes the negated model; the certified receipt is matched to its capture.",
    ),
    (
        "quantified_eval/bit_vector/symbolic.rs",
        "session::Session",
        "Builds the private negated model query.",
    ),
    (
        "quantified_eval/bit_vector/symbolic/closed_points.rs",
        "session::CheckedQuantifiedBvGround",
        "Refutes the negated instance; the certified receipt is matched to its capture.",
    ),
    (
        "quantified_eval/bit_vector/symbolic/universals.rs",
        "session::QuantifiedBvGroundOutcome",
        "The answers of the ground decision below.",
    ),
    (
        "quantified_eval/bit_vector/symbolic/universals.rs",
        "session::decide_quantified_bv_ground",
        "SAT only proposes candidates and points; UNSAT carries a certified receipt matched to its capture.",
    ),
    (
        "quantified_eval/bit_vector/symbolic/universals/positive.rs",
        "session::CheckedQuantifiedBvGround",
        "Refutes the strengthened negated model; the certified receipt is matched to its capture.",
    ),
    (
        "quantified_lemma.rs",
        "session::CheckedQuantifiedBvGround",
        "Refutes the ground query of the stream's facts; the certified receipt is matched to its capture.",
    ),
    (
        "quantified_lemma.rs",
        "session::Session",
        "Builds the private ground query.",
    ),
];

/// The identifiers and punctuation of a source file, without comment lines and inline test modules.
fn product_tokens(source: &str) -> Vec<String> {
    let mut tokens: Vec<String> = Vec::new();
    let mut test_only = false;
    let mut lines = source.lines();
    while let Some(line) = lines.next() {
        if line.trim_start().starts_with("//") {
            continue;
        }
        if line.starts_with("#[cfg(test") || line.starts_with("#[cfg(all(test") {
            test_only = true;
        } else if !line.starts_with("#[") {
            if test_only && line.contains("mod ") && line.ends_with('{') {
                // rustfmt closes a top-level module at column zero.
                lines.by_ref().find(|inner| *inner == "}");
                test_only = false;
                continue;
            }
            test_only = false;
        }
        let mut rest = line;
        while let Some(first) = rest.chars().next() {
            let word = rest
                .find(|character: char| !character.is_alphanumeric() && character != '_')
                .unwrap_or(rest.len());
            let length = match word {
                0 if rest.starts_with("::") => 2,
                0 => first.len_utf8(),
                word => word,
            };
            if !first.is_whitespace() {
                tokens.push(rest[..length].to_owned());
            }
            rest = &rest[length..];
        }
    }
    tokens
}

/// Adds the paths that start at `tokens[at]`, one per name of a `use` group and cut after the
/// first type name, and returns the position after them.
fn paths(tokens: &[String], mut at: usize, prefix: &str, found: &mut BTreeSet<String>) -> usize {
    let token = |at: usize| tokens.get(at).map_or("", String::as_str);
    if token(at) == "{" {
        at += 1;
        while !matches!(token(at), "}" | "") {
            at = match token(at) {
                "," => at + 1,
                "as" => at + 2,
                _ => paths(tokens, at, prefix, found),
            };
        }
        return at + 1;
    }
    let path = format!("{prefix}{}", token(at));
    if token(at + 1) == "::" && !token(at).starts_with(char::is_uppercase) {
        return paths(tokens, at + 2, &format!("{path}::"), found);
    }
    found.insert(path);
    at + 1
}

/// The solver symbols that certifier product code names, including solving calls on a session.
fn solver_symbols(source: &str) -> BTreeSet<String> {
    let tokens = product_tokens(source);
    let mut found = BTreeSet::new();
    for (at, token) in tokens.iter().enumerate() {
        let next = |offset: usize| tokens.get(at + offset).map_or("", String::as_str);
        if token == "session" && next(1) == "." && next(2).starts_with("check") {
            found.insert(format!("session.{}", next(2)));
        }
        // `engine` and `session` are also ordinary variable names.
        let is_path = matches!(next(1), "::" | "as") || !matches!(&**token, "engine" | "session");
        if SOLVER_MODULES.contains(&&**token) && is_path {
            paths(&tokens, at, "", &mut found);
        }
    }
    // The assertion identity is plain data that certificates carry.
    found.remove("session::AssertionId");
    found
}

#[test]
fn certify_sources_exclude_solver_semantics_modules() {
    let root = Path::new(&std::env::var_os("CARGO_MANIFEST_DIR").expect("run via cargo test"))
        .join("src/certify");
    let mut directories = vec![root.clone()];
    let mut found = BTreeSet::new();
    while let Some(directory) = directories.pop() {
        for entry in fs::read_dir(directory).unwrap() {
            let path = entry.unwrap().path();
            let file = path.strip_prefix(&root).unwrap().to_str().unwrap();
            if path.is_dir() {
                directories.push(path);
            } else if file.ends_with(".rs")
                && !file.ends_with("tests.rs")
                && !TEST_SUPPORT.contains(&file)
            {
                for symbol in solver_symbols(&fs::read_to_string(&path).unwrap()) {
                    found.insert((file.to_owned(), symbol));
                }
            }
        }
    }
    let listed: BTreeSet<_> = CROSSINGS
        .iter()
        .map(|(file, symbol, _)| ((*file).to_owned(), (*symbol).to_owned()))
        .collect();
    let unlisted: Vec<_> = found.difference(&listed).collect();
    assert!(
        unlisted.is_empty(),
        "certifier code reaches the solver outside CROSSINGS: {unlisted:#?}"
    );
    let stale: Vec<_> = listed.difference(&found).collect();
    assert!(
        stale.is_empty(),
        "CROSSINGS entries without a crossing: {stale:#?}"
    );
}

#[test]
fn the_boundary_scan_reads_groups_calls_and_whole_names() {
    let symbols = |source: &str| solver_symbols(source).into_iter().collect::<Vec<_>>();
    assert_eq!(
        symbols(
            "use crate::{engine::{fp::blast::{Blast as B, Id}, dag}, session::{self, AssertionId}};"
        ),
        [
            "engine::dag",
            "engine::fp::blast::Blast",
            "engine::fp::blast::Id",
            "session::self"
        ]
    );
    assert_eq!(
        symbols("let status = projection\n    .session\n    .check(&[], limits);"),
        ["session.check"]
    );
    assert_eq!(
        symbols("crate::model_eval::evaluate(x)"),
        ["model_eval::evaluate"]
    );
    assert!(symbols(
        "// crate::engine::dag\nfn partial_model_evaluation(session: &mut S) { session.assert(a) }\n\
         #[cfg(test)]\nmod tests {\n    use crate::session::Session;\n}\n"
    )
    .is_empty());
}

#[test]
fn disabled_sink_does_not_build_a_certificate_step() {
    assert_eq!(std::mem::size_of::<DisabledCertificateSink>(), 0);
    let mut sink = DisabledCertificateSink;
    let mut built = false;
    let outcome = sink.submit_with(|| {
        built = true;
        panic!("disabled sink evaluated certificate payload")
    });
    assert!(!built);
    assert_eq!(
        outcome,
        CertificateOutcome::Incomplete(CertificateIncomplete::CertificationDisabled)
    );
}

#[test]
fn sat_term_bindings_authenticate_exact_vectors_and_directions() {
    let mut session = Session::new();
    let p_decl = session.declare("sat-p", &[], session.bool_sort()).unwrap();
    let q_decl = session.declare("sat-q", &[], session.bool_sort()).unwrap();
    let p = session.apply(p_decl, &[]).unwrap();
    let q = session.apply(q_decl, &[]).unwrap();
    let and = session.construct(Operator::And, &[p, q]).unwrap();
    session.assert(and, None).unwrap();
    let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
    let literal = |variable, positive| SatLiteral { variable, positive };
    let forward = vec![
        vec![literal(2, false), literal(0, true)].into_boxed_slice(),
        vec![literal(2, false), literal(1, true)].into_boxed_slice(),
    ];
    let reverse =
        vec![vec![literal(2, true), literal(0, false), literal(1, false)].into_boxed_slice()];
    for direction in [
        DefinitionDirection::Forward,
        DefinitionDirection::Reverse,
        DefinitionDirection::Both,
    ] {
        let clauses = match direction {
            DefinitionDirection::Forward => forward.clone(),
            DefinitionDirection::Reverse => reverse.clone(),
            DefinitionDirection::Both => forward.iter().chain(&reverse).cloned().collect(),
        };
        for mutation in 0..8 {
            let (mut builder, mut checker) = start(&snapshot, UnsatEvidenceLevel::Full);
            for (variable, term) in [(0, p), (1, q)] {
                accept(
                    &mut checker,
                    builder.step(CertificateRule::SatAtom {
                        variable,
                        term: TermRef::Original(term),
                    }),
                );
            }
            accept(
                &mut checker,
                builder.step(CertificateRule::SatAtom {
                    variable: 2,
                    term: TermRef::Original(and),
                }),
            );
            let mut clauses = clauses.clone();
            let mut variable = 2;
            let mut term = TermRef::Original(and);
            let mut claimed_direction = direction;
            match mutation {
                1 => clauses[0][0].positive = !clauses[0][0].positive,
                2 => clauses[0][0].variable = 3,
                3 => {
                    clauses.pop();
                }
                4 => variable = 0,
                5 => term = TermRef::Original(p),
                6 => clauses[0].swap(0, 1),
                7 => {
                    claimed_direction = match direction {
                        DefinitionDirection::Both => DefinitionDirection::Forward,
                        _ => DefinitionDirection::Both,
                    }
                }
                _ => {}
            }
            let outcome = checker.submit(builder.step(CertificateRule::SatDefinition {
                variable,
                term,
                direction: claimed_direction,
                auxiliaries: Box::new([]),
                clauses: clauses.into_boxed_slice(),
                scope: ScopeId::FULL,
            }));
            if mutation == 0 && direction != DefinitionDirection::Reverse {
                assert!(matches!(outcome, CertificateOutcome::Accepted(_)));
            } else {
                assert_eq!(
                    outcome,
                    CertificateOutcome::Rejected(CertificateError::InvalidDefinition),
                    "{direction:?}, mutation {mutation}"
                );
            }
        }
    }
    let (mut builder, mut checker) = start(&snapshot, UnsatEvidenceLevel::Lemma);
    accept(
        &mut checker,
        builder.step(CertificateRule::SatAtom {
            variable: 0,
            term: TermRef::Original(p),
        }),
    );
    assert_eq!(
        checker.submit(builder.step(CertificateRule::SatAtom {
            variable: 0,
            term: TermRef::Original(q)
        })),
        CertificateOutcome::Rejected(CertificateError::InvalidDefinition)
    );
}

#[test]
fn sat_roots_and_lrat_use_the_same_sat_atoms() {
    let mut session = Session::new();
    let p_decl = session.declare("map-p", &[], session.bool_sort()).unwrap();
    let q_decl = session.declare("map-q", &[], session.bool_sort()).unwrap();
    let p = session.apply(p_decl, &[]).unwrap();
    let q = session.apply(q_decl, &[]).unwrap();
    let or = session.construct(Operator::Or, &[p, q]).unwrap();
    let not_p = session.construct(Operator::Not, &[p]).unwrap();
    let not_q = session.construct(Operator::Not, &[q]).unwrap();
    let or_root = session.assert(or, None).unwrap();
    let p_root = session.assert(not_p, None).unwrap();
    let q_root = session.assert(not_q, None).unwrap();
    let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
    let (mut builder, mut checker) = start(&snapshot, UnsatEvidenceLevel::Full);
    let literal = |variable, positive| SatLiteral { variable, positive };
    for (variable, term) in [(0, p), (1, q)] {
        accept(
            &mut checker,
            builder.step(CertificateRule::SatAtom {
                variable,
                term: TermRef::Original(term),
            }),
        );
    }
    for (term, variable) in [(not_p, 0), (not_q, 1)] {
        accept(
            &mut checker,
            builder.step(CertificateRule::SatLiteralAlias {
                term: TermRef::Original(term),
                literal: literal(variable, false),
            }),
        );
    }
    accept(
        &mut checker,
        builder.step(CertificateRule::SatAtom {
            variable: 2,
            term: TermRef::Original(or),
        }),
    );
    let definition = accept(
        &mut checker,
        builder.step(CertificateRule::SatDefinition {
            variable: 2,
            term: TermRef::Original(or),
            direction: DefinitionDirection::Both,
            auxiliaries: Box::new([]),
            clauses: vec![
                vec![literal(2, false), literal(0, true), literal(1, true)].into_boxed_slice(),
                vec![literal(2, true), literal(0, false)].into_boxed_slice(),
                vec![literal(2, true), literal(1, false)].into_boxed_slice(),
            ]
            .into_boxed_slice(),
            scope: ScopeId::FULL,
        }),
    );
    let mut roots = Vec::new();
    for (occurrence, unit) in [
        (or_root, literal(2, true)),
        (p_root, literal(0, false)),
        (q_root, literal(1, false)),
    ] {
        roots.push(accept(
            &mut checker,
            builder.step(CertificateRule::SatRoot {
                occurrence: InputOccurrence::Assertion(occurrence),
                clause: vec![unit].into_boxed_slice(),
            }),
        ));
    }
    let empty = accept(
        &mut checker,
        builder.rup(
            Box::new([]),
            vec![
                AcceptedClauseId::new(roots[0], 0),
                AcceptedClauseId::new(roots[1], 0),
                AcceptedClauseId::new(definition, 0),
                AcceptedClauseId::new(roots[2], 0),
            ]
            .into_boxed_slice(),
            ScopeId::FULL,
        ),
    );
    accept(
        &mut checker,
        builder.step(CertificateRule::FinalConflict {
            premise: empty,
            requested: UnsatEvidenceLevel::Full,
        }),
    );
    assert_eq!(checker.certified_level(), Some(UnsatEvidenceLevel::Full));
}

fn pg_and_definition_step(
    builder: &mut CertificateBuilder,
    checker: &mut CertificateChecker<'_>,
    terms: [Term; 3],
    direction: DefinitionDirection,
) -> CertificateStep {
    for (variable, term) in terms.into_iter().enumerate() {
        accept(
            checker,
            builder.step(CertificateRule::SatAtom {
                variable: variable as u32,
                term: TermRef::Original(term),
            }),
        );
    }
    let literal = |variable, positive| SatLiteral { variable, positive };
    let mut clauses = Vec::new();
    if direction != DefinitionDirection::Reverse {
        clauses.extend([
            vec![literal(2, false), literal(0, true)].into_boxed_slice(),
            vec![literal(2, false), literal(1, true)].into_boxed_slice(),
        ]);
    }
    if direction != DefinitionDirection::Forward {
        clauses
            .push(vec![literal(2, true), literal(0, false), literal(1, false)].into_boxed_slice());
    }
    builder.step(CertificateRule::SatDefinition {
        variable: 2,
        term: TermRef::Original(terms[2]),
        direction,
        auxiliaries: Box::new([]),
        clauses: clauses.into_boxed_slice(),
        scope: ScopeId::FULL,
    })
}

#[test]
fn pg_shared_both_occurrences_rejects_forward_subset() {
    let mut session = Session::new();
    let p_decl = session.declare("pg-p", &[], session.bool_sort()).unwrap();
    let q_decl = session.declare("pg-q", &[], session.bool_sort()).unwrap();
    let p = session.apply(p_decl, &[]).unwrap();
    let q = session.apply(q_decl, &[]).unwrap();
    let and = session.construct(Operator::And, &[p, q]).unwrap();
    let not_and = session.construct(Operator::Not, &[and]).unwrap();
    session.assert(and, None).unwrap();
    session.assert(not_and, None).unwrap();
    let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
    for direction in [
        DefinitionDirection::Forward,
        DefinitionDirection::Reverse,
        DefinitionDirection::Both,
    ] {
        let (mut builder, mut checker) = start(&snapshot, UnsatEvidenceLevel::Full);
        let step = pg_and_definition_step(&mut builder, &mut checker, [p, q, and], direction);
        let before = checker.live_step_count();
        let outcome = checker.submit(step);
        if direction == DefinitionDirection::Both {
            assert!(matches!(outcome, CertificateOutcome::Accepted(_)));
        } else {
            assert_eq!(
                outcome,
                CertificateOutcome::Rejected(CertificateError::InvalidDefinition)
            );
            assert_eq!(checker.live_step_count(), before);
            assert_eq!(checker.retained_raw_literals_for_test(), 0);
        }
    }
}

#[test]
fn pg_occurrence_direction_covers_source_contexts() {
    for (context, required) in [
        ("root", DefinitionDirection::Forward),
        ("not", DefinitionDirection::Reverse),
        ("double-not", DefinitionDirection::Forward),
        ("and", DefinitionDirection::Forward),
        ("or", DefinitionDirection::Forward),
        ("negative-and", DefinitionDirection::Reverse),
        ("negative-or", DefinitionDirection::Reverse),
        ("antecedent", DefinitionDirection::Reverse),
        ("consequent", DefinitionDirection::Forward),
        ("negative-antecedent", DefinitionDirection::Forward),
        ("ite-condition", DefinitionDirection::Both),
        ("ite-then", DefinitionDirection::Forward),
        ("negative-ite-else", DefinitionDirection::Reverse),
        ("xor", DefinitionDirection::Both),
        ("equal", DefinitionDirection::Both),
        ("distinct", DefinitionDirection::Both),
        ("bool-uf", DefinitionDirection::Both),
        ("term-uf", DefinitionDirection::Both),
        ("term-ite", DefinitionDirection::Both),
        ("shared-nested", DefinitionDirection::Both),
    ] {
        let mut session = Session::new();
        let p_decl = session.declare("pg-p", &[], session.bool_sort()).unwrap();
        let q_decl = session.declare("pg-q", &[], session.bool_sort()).unwrap();
        let p = session.apply(p_decl, &[]).unwrap();
        let q = session.apply(q_decl, &[]).unwrap();
        let and = session.construct(Operator::And, &[p, q]).unwrap();
        let not_and = session.construct(Operator::Not, &[and]).unwrap();
        let root = match context {
            "root" => and,
            "not" => not_and,
            "double-not" => session.construct(Operator::Not, &[not_and]).unwrap(),
            "and" | "negative-and" => session.construct(Operator::And, &[and, p]).unwrap(),
            "or" | "negative-or" => session.construct(Operator::Or, &[and, p]).unwrap(),
            "antecedent" | "negative-antecedent" => {
                session.construct(Operator::Implies, &[and, p]).unwrap()
            }
            "consequent" => session.construct(Operator::Implies, &[p, and]).unwrap(),
            "ite-condition" => session.construct(Operator::Ite, &[and, p, q]).unwrap(),
            "ite-then" => session.construct(Operator::Ite, &[p, and, q]).unwrap(),
            "negative-ite-else" => session.construct(Operator::Ite, &[p, q, and]).unwrap(),
            "xor" => session.construct(Operator::Xor, &[and, p]).unwrap(),
            "equal" => session.construct(Operator::Equal, &[and, p]).unwrap(),
            "distinct" => session.construct(Operator::Distinct, &[and, p]).unwrap(),
            "bool-uf" => {
                let f = session
                    .declare("pg-f", &[session.bool_sort()], session.bool_sort())
                    .unwrap();
                session.apply(f, &[and]).unwrap()
            }
            "term-uf" | "term-ite" => {
                let sort = session.declare_sort("PgU").unwrap();
                let a_decl = session.declare("pg-a", &[], sort).unwrap();
                let b_decl = session.declare("pg-b", &[], sort).unwrap();
                let a = session.apply(a_decl, &[]).unwrap();
                let b = session.apply(b_decl, &[]).unwrap();
                let term = if context == "term-uf" {
                    let f = session
                        .declare("pg-f", &[session.bool_sort()], sort)
                        .unwrap();
                    session.apply(f, &[and]).unwrap()
                } else {
                    session.construct(Operator::Ite, &[and, a, b]).unwrap()
                };
                session.construct(Operator::Equal, &[term, a]).unwrap()
            }
            "shared-nested" => {
                let positive = session.construct(Operator::Or, &[and, p]).unwrap();
                session.assert(positive, None).unwrap();
                session.construct(Operator::And, &[q, not_and]).unwrap()
            }
            _ => unreachable!(),
        };
        let root = if context.starts_with("negative-") {
            session.construct(Operator::Not, &[root]).unwrap()
        } else {
            root
        };
        session.assert(root, None).unwrap();
        let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
        for direction in [
            DefinitionDirection::Forward,
            DefinitionDirection::Reverse,
            DefinitionDirection::Both,
        ] {
            let (mut builder, mut checker) = start(&snapshot, UnsatEvidenceLevel::Lemma);
            let step = pg_and_definition_step(&mut builder, &mut checker, [p, q, and], direction);
            let outcome = checker.submit(step);
            if direction == required || direction == DefinitionDirection::Both {
                assert!(
                    matches!(outcome, CertificateOutcome::Accepted(_)),
                    "{context}: {direction:?}"
                );
            } else {
                assert_eq!(
                    outcome,
                    CertificateOutcome::Rejected(CertificateError::InvalidDefinition),
                    "{context}: {direction:?}"
                );
            }
        }
    }
}

#[test]
fn pg_polarity_control_discards_partial_scan() {
    use crate::check_control::{CheckControl, StopReason};
    use std::cell::Cell;
    use std::rc::Rc;
    use std::time::Duration;

    let mut session = Session::new();
    let p_decl = session.declare("pg-p", &[], session.bool_sort()).unwrap();
    let q_decl = session.declare("pg-q", &[], session.bool_sort()).unwrap();
    let p = session.apply(p_decl, &[]).unwrap();
    let q = session.apply(q_decl, &[]).unwrap();
    let and = session.construct(Operator::And, &[p, q]).unwrap();
    let not_and = session.construct(Operator::Not, &[and]).unwrap();
    session.assert(and, None).unwrap();
    session.assert(not_and, None).unwrap();
    let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
    let (mut builder, mut checker) = start(&snapshot, UnsatEvidenceLevel::Lemma);
    let step = pg_and_definition_step(
        &mut builder,
        &mut checker,
        [p, q, and],
        DefinitionDirection::Forward,
    );
    let polls = Rc::new(Cell::new(0));
    let control = CheckControl::with_test_clock(
        &CheckLimits {
            timeout: Some(Duration::from_millis(1)),
            ..CheckLimits::default()
        },
        {
            let polls = Rc::clone(&polls);
            move || {
                polls.set(polls.get() + 1);
                if polls.get() >= 4 {
                    Duration::from_millis(1)
                } else {
                    Duration::ZERO
                }
            }
        },
    );
    assert_eq!(
        checker.submit_with_control(step.clone(), &control),
        Err(StopReason::TimedOut)
    );
    assert_eq!(checker.emitted_step_count(), 3);
    assert_eq!(checker.live_step_count(), 3);
    let control = CheckControl::new(&CheckLimits::default());
    assert_eq!(
        checker.submit_with_control(step, &control),
        Ok(CertificateOutcome::Rejected(
            CertificateError::InvalidDefinition
        ))
    );
}

#[test]
fn pg_defined_assumptions_require_both_directions() {
    use crate::command::{execute, CommandOutcomeKind, CommandRequest};
    use crate::reader::{ReadOutcome, SExprReader};

    for assumption in ["guard", "(not guard)"] {
        let script = format!("(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(define-fun guard () Bool (and p q))(assert p)(check-sat-assuming ({assumption}))");
        let mut session = Session::new();
        let mut reader = SExprReader::new("pg.smt2");
        reader.feed(script.as_bytes()).unwrap();
        reader.finish();
        let mut snapshot = None;
        while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
            let outcome = execute(&mut session, form, CheckLimits::default()).unwrap();
            if let CommandOutcomeKind::Request(CommandRequest::Check(prepared)) = outcome.kind {
                snapshot = Some(prepared.into_ready().unwrap().0);
            }
        }
        let snapshot = snapshot.unwrap();
        let and = snapshot.assumptions()[0].atom;
        let args = &snapshot.term(and).unwrap().arguments;
        for direction in [
            DefinitionDirection::Forward,
            DefinitionDirection::Reverse,
            DefinitionDirection::Both,
        ] {
            let (mut builder, mut checker) = start(&snapshot, UnsatEvidenceLevel::Lemma);
            let step = pg_and_definition_step(
                &mut builder,
                &mut checker,
                [args[0], args[1], and],
                direction,
            );
            let outcome = checker.submit(step);
            if direction == DefinitionDirection::Both {
                assert!(matches!(outcome, CertificateOutcome::Accepted(_)));
            } else {
                assert_eq!(
                    outcome,
                    CertificateOutcome::Rejected(CertificateError::InvalidDefinition)
                );
            }
        }
    }
}

#[test]
fn lowered_sat_roots_check_exact_vectors_and_occurrences() {
    let mut session = Session::new();
    let bool_sort = session.bool_sort();
    let pd = session.declare("lower-p", &[], bool_sort).unwrap();
    let qd = session.declare("lower-q", &[], bool_sort).unwrap();
    let rd = session.declare("lower-r", &[], bool_sort).unwrap();
    let p = session.apply(pd, &[]).unwrap();
    let q = session.apply(qd, &[]).unwrap();
    let r = session.apply(rd, &[]).unwrap();
    let and = session.construct(Operator::And, &[p, q]).unwrap();
    let or = session.construct(Operator::Or, &[p, q]).unwrap();
    let not_and = session.construct(Operator::Not, &[and]).unwrap();
    let not_or = session.construct(Operator::Not, &[or]).unwrap();
    let implies = session.construct(Operator::Implies, &[p, q]).unwrap();
    let not_implies = session.construct(Operator::Not, &[implies]).unwrap();
    let nested = session.construct(Operator::And, &[and, r]).unwrap();
    let truth = session.construct(Operator::BoolConst(true), &[]).unwrap();
    let falsity = session.construct(Operator::BoolConst(false), &[]).unwrap();
    let roots = [
        and,
        or,
        not_and,
        not_or,
        implies,
        not_implies,
        nested,
        truth,
        falsity,
    ];
    let occurrences: Vec<_> = roots
        .iter()
        .map(|&term| session.assert(term, None).unwrap())
        .collect();
    let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
    let literal = |variable, positive| SatLiteral { variable, positive };
    let expected = [
        vec![vec![literal(1, true)], vec![literal(0, true)]],
        vec![vec![literal(0, true), literal(1, true)]],
        vec![vec![literal(0, false), literal(1, false)]],
        vec![vec![literal(1, false)], vec![literal(0, false)]],
        vec![vec![literal(0, false), literal(1, true)]],
        vec![vec![literal(1, false)], vec![literal(0, true)]],
        vec![
            vec![literal(2, true)],
            vec![literal(1, true)],
            vec![literal(0, true)],
        ],
        vec![],
        vec![vec![]],
    ];
    for (&occurrence, clauses) in occurrences.iter().zip(expected) {
        for mutation in 0..5 {
            let (mut builder, mut checker) = start(&snapshot, UnsatEvidenceLevel::Full);
            for (variable, term) in [p, q, r].into_iter().enumerate() {
                accept(
                    &mut checker,
                    builder.step(CertificateRule::SatAtom {
                        variable: variable as u32,
                        term: TermRef::Original(term),
                    }),
                );
            }
            let mut actual = clauses.clone();
            let source = if mutation == 4 {
                InputOccurrence::Assumption(0)
            } else {
                InputOccurrence::Assertion(occurrence)
            };
            match mutation {
                1 => {
                    if let Some(lit) = actual.first_mut().and_then(|c| c.first_mut()) {
                        lit.positive = !lit.positive;
                    } else {
                        actual.push(vec![literal(0, true)]);
                    }
                }
                2 => {
                    if actual.pop().is_none() {
                        actual.push(vec![]);
                    }
                }
                3 => {
                    actual.push(vec![literal(2, true)]);
                }
                _ => {}
            }
            let before = checker.live_step_count();
            let outcome = checker.submit(
                builder.step(CertificateRule::SatRootLowering {
                    occurrence: source,
                    clauses: actual
                        .into_iter()
                        .map(Vec::into_boxed_slice)
                        .collect::<Vec<_>>()
                        .into_boxed_slice(),
                }),
            );
            if mutation == 0 {
                assert!(
                    matches!(outcome, CertificateOutcome::Accepted(_)),
                    "{outcome:?}"
                );
            } else {
                assert!(
                    matches!(outcome, CertificateOutcome::Rejected(_)),
                    "mutation {mutation}: {outcome:?}"
                );
                assert_eq!(checker.live_step_count(), before);
                assert_eq!(checker.retained_raw_literals_for_test(), 0);
            }
        }
    }
}

#[test]
fn sat_equality_aliases_preserve_sides_sign_and_binding() {
    let mut session = Session::new();
    let sort = session.declare_sort("alias-U").unwrap();
    let mut terms = Vec::new();
    for name in ["alias-a", "alias-b", "alias-c"] {
        let declaration = session.declare(name, &[], sort).unwrap();
        terms.push(session.apply(declaration, &[]).unwrap());
    }
    let ab = session.construct(Operator::Equal, &terms[..2]).unwrap();
    let ba = session
        .construct(Operator::Equal, &[terms[1], terms[0]])
        .unwrap();
    let ac = session
        .construct(Operator::Equal, &[terms[0], terms[2]])
        .unwrap();
    let distinct = session.construct(Operator::Distinct, &terms[..2]).unwrap();
    for term in [ab, ba, ac, distinct] {
        session.assert(term, None).unwrap();
    }
    let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
    for (source, positive) in [(ab, true), (ba, true), (distinct, false)] {
        for mutation in 0..4 {
            let (mut builder, mut checker) = start(&snapshot, UnsatEvidenceLevel::Full);
            let (fresh, step) = builder.fresh_term(
                snapshot.bool_sort(),
                Operator::Equal,
                vec![TermRef::Original(terms[0]), TermRef::Original(terms[1])].into_boxed_slice(),
            );
            accept(&mut checker, step);
            accept(
                &mut checker,
                builder.step(CertificateRule::SatAtom {
                    variable: 0,
                    term: TermRef::Fresh(fresh),
                }),
            );
            accept(
                &mut checker,
                builder.step(CertificateRule::SatEqualityAtom {
                    variable: 0,
                    left: TermRef::Original(terms[0]),
                    right: TermRef::Original(terms[1]),
                }),
            );
            if mutation == 3 {
                accept(
                    &mut checker,
                    builder.step(CertificateRule::SatAtom {
                        variable: 1,
                        term: TermRef::Original(source),
                    }),
                );
            }
            let before = checker.live_step_count();
            let outcome = checker.submit(builder.step(CertificateRule::SatLiteralAlias {
                term: TermRef::Original(if mutation == 2 { ac } else { source }),
                literal: SatLiteral {
                    variable: 0,
                    positive: if mutation == 1 { !positive } else { positive },
                },
            }));
            if mutation == 0 {
                assert!(
                    matches!(outcome, CertificateOutcome::Accepted(_)),
                    "{outcome:?}"
                );
            } else {
                assert!(
                    matches!(outcome, CertificateOutcome::Rejected(_)),
                    "{outcome:?}"
                );
                assert_eq!(checker.live_step_count(), before);
            }
        }
    }
}

#[test]
fn sat_boolean_folding_checks_all_operands_and_branch_signs() {
    let mut session = Session::new();
    let bool_sort = session.bool_sort();
    let pd = session.declare("fold-p", &[], bool_sort).unwrap();
    let qd = session.declare("fold-q", &[], bool_sort).unwrap();
    let p = session.apply(pd, &[]).unwrap();
    let q = session.apply(qd, &[]).unwrap();
    let roots = [
        session.construct(Operator::And, &[p, p]).unwrap(),
        session.construct(Operator::Or, &[p, p]).unwrap(),
        session.construct(Operator::Ite, &[q, p, p]).unwrap(),
        session.construct(Operator::And, &[p, q]).unwrap(),
        session.construct(Operator::Or, &[p, q]).unwrap(),
        session.construct(Operator::Ite, &[q, p, q]).unwrap(),
    ];
    for &root in &roots {
        session.assert(root, None).unwrap();
    }
    let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
    for (index, root) in roots.into_iter().enumerate() {
        for positive in [false, true] {
            let (mut builder, mut checker) = start(&snapshot, UnsatEvidenceLevel::Full);
            for (variable, term) in [p, q].into_iter().enumerate() {
                accept(
                    &mut checker,
                    builder.step(CertificateRule::SatAtom {
                        variable: variable as u32,
                        term: TermRef::Original(term),
                    }),
                );
            }
            let before = checker.live_step_count();
            let outcome = checker.submit(builder.step(CertificateRule::SatLiteralAlias {
                term: TermRef::Original(root),
                literal: SatLiteral {
                    variable: 0,
                    positive,
                },
            }));
            if index < 3 && positive {
                assert!(
                    matches!(outcome, CertificateOutcome::Accepted(_)),
                    "{outcome:?}"
                );
            } else {
                assert!(
                    matches!(outcome, CertificateOutcome::Rejected(_)),
                    "{index}, {positive}: {outcome:?}"
                );
                assert_eq!(checker.live_step_count(), before);
            }
        }
    }
}

#[test]
fn sat_associative_flattening_checks_leaves_order_polarity_and_scope() {
    let literal = |variable, positive| SatLiteral { variable, positive };
    for operator in [Operator::And, Operator::Or] {
        for required in [
            DefinitionDirection::Forward,
            DefinitionDirection::Reverse,
            DefinitionDirection::Both,
        ] {
            let mut session = Session::new();
            let sort = session.bool_sort();
            let mut atoms = Vec::new();
            for name in ["flat-p", "flat-q", "flat-r"] {
                let decl = session.declare(name, &[], sort).unwrap();
                atoms.push(session.apply(decl, &[]).unwrap());
            }
            let inner = session.construct(operator, &atoms[..2]).unwrap();
            let root = session.construct(operator, &[inner, atoms[2]]).unwrap();
            let assertion = match required {
                DefinitionDirection::Forward => root,
                DefinitionDirection::Reverse => session.construct(Operator::Not, &[root]).unwrap(),
                DefinitionDirection::Both => session
                    .construct(Operator::Equal, &[root, atoms[0]])
                    .unwrap(),
            };
            session.assert(assertion, None).unwrap();
            let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
            let and = operator == Operator::And;
            let operands = [2, 0, 1];
            let binary = operands
                .iter()
                .map(|&v| vec![literal(3, !and), literal(v, and)].into_boxed_slice())
                .collect::<Vec<_>>();
            let long = std::iter::once(literal(3, and))
                .chain(operands.iter().map(|&v| literal(v, !and)))
                .collect::<Vec<_>>()
                .into_boxed_slice();
            let (forward, reverse) = if and {
                (binary, vec![long])
            } else {
                (vec![long], binary)
            };
            for mutation in 0..9 {
                let (mut builder, mut checker) = start(&snapshot, UnsatEvidenceLevel::Full);
                for (variable, term) in atoms.iter().copied().chain([root]).enumerate() {
                    accept(
                        &mut checker,
                        builder.step(CertificateRule::SatAtom {
                            variable: variable as u32,
                            term: TermRef::Original(term),
                        }),
                    );
                }
                let mut clauses = Vec::new();
                if required != DefinitionDirection::Reverse {
                    clauses.extend(forward.clone());
                }
                if required != DefinitionDirection::Forward {
                    clauses.extend(reverse.clone());
                }
                let mut direction = required;
                let mut scope = ScopeId::FULL;
                let mut term = TermRef::Original(root);
                let mut variable = 3;
                match mutation {
                    1 => clauses[0][1].positive = !clauses[0][1].positive,
                    2 => clauses[0][1].variable = 99,
                    3 => {
                        clauses.pop();
                    }
                    4 => {
                        if clauses[0].len() > 2 {
                            clauses[0].swap(1, 2);
                        } else {
                            clauses.swap(0, 1);
                        }
                    }
                    5 => scope = ScopeId::from_raw(99),
                    6 => {
                        direction = match required {
                            DefinitionDirection::Both => DefinitionDirection::Forward,
                            _ => DefinitionDirection::Both,
                        }
                    }
                    7 => term = TermRef::Original(inner),
                    8 => variable = 0,
                    _ => {}
                }
                let before = checker.live_step_count();
                let outcome = checker.submit(builder.step(CertificateRule::SatDefinition {
                    variable,
                    term,
                    direction,
                    auxiliaries: Box::new([]),
                    clauses: clauses.into_boxed_slice(),
                    scope,
                }));
                if mutation == 0 {
                    assert!(
                        matches!(outcome, CertificateOutcome::Accepted(_)),
                        "{operator:?} {required:?}: {outcome:?}"
                    );
                } else {
                    assert!(
                        matches!(outcome, CertificateOutcome::Rejected(_)),
                        "{operator:?} {required:?} mutation {mutation}: {outcome:?}"
                    );
                    assert_eq!(checker.live_step_count(), before);
                }
            }
        }
    }
}

#[test]
fn sat_flattening_rejects_unbound_shared_and_mixed_children() {
    for (child_operator, repeated) in [(Operator::And, true), (Operator::Or, false)] {
        let mut session = Session::new();
        let sort = session.bool_sort();
        let pd = session.declare("flat-shared-p", &[], sort).unwrap();
        let qd = session.declare("flat-shared-q", &[], sort).unwrap();
        let p = session.apply(pd, &[]).unwrap();
        let q = session.apply(qd, &[]).unwrap();
        let child = session.construct(child_operator, &[p, q]).unwrap();
        let root = session
            .construct(Operator::And, &[child, if repeated { child } else { p }])
            .unwrap();
        session.assert(root, None).unwrap();
        let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
        let (mut builder, mut checker) = start(&snapshot, UnsatEvidenceLevel::Full);
        for (variable, term) in [p, q, root].into_iter().enumerate() {
            accept(
                &mut checker,
                builder.step(CertificateRule::SatAtom {
                    variable: variable as u32,
                    term: TermRef::Original(term),
                }),
            );
        }
        let literal = |variable, positive| SatLiteral { variable, positive };
        let clauses = vec![
            vec![literal(2, false), literal(0, true)].into_boxed_slice(),
            vec![literal(2, false), literal(1, true)].into_boxed_slice(),
        ]
        .into_boxed_slice();
        let before = checker.live_step_count();
        let outcome = checker.submit(builder.step(CertificateRule::SatDefinition {
            variable: 2,
            term: TermRef::Original(root),
            direction: DefinitionDirection::Forward,
            auxiliaries: Box::new([]),
            clauses,
            scope: ScopeId::FULL,
        }));
        assert!(
            matches!(outcome, CertificateOutcome::Rejected(_)),
            "{outcome:?}"
        );
        assert_eq!(checker.live_step_count(), before);
    }
}

#[test]
fn conjunct_elimination_checks_paths_occurrences_and_premise_lifetime() {
    let mut session = Session::new();
    let p = session
        .declare("conjunct-p", &[], session.bool_sort())
        .unwrap();
    let q = session
        .declare("conjunct-q", &[], session.bool_sort())
        .unwrap();
    let p = session.apply(p, &[]).unwrap();
    let q = session.apply(q, &[]).unwrap();
    let disjunction = session.construct(Operator::Or, &[p, q]).unwrap();
    let inner = session.construct(Operator::And, &[q, disjunction]).unwrap();
    let root = session.construct(Operator::And, &[p, inner]).unwrap();
    let assertion = session.assert(root, None).unwrap();
    let other = session.assert(p, None).unwrap();
    let snapshot = session.prepare_query(&[q], CheckLimits::default()).unwrap();
    let derive = |builder: &mut CertificateBuilder, premise, path: &[u32], term| {
        builder.step(CertificateRule::ConjunctElimination {
            premise,
            path: path.to_vec().into_boxed_slice(),
            term: TermRef::Original(term),
        })
    };
    for (path, term) in [(&[1, 0][..], q), (&[1, 1][..], disjunction)] {
        let (mut builder, mut checker) = start(&snapshot, UnsatEvidenceLevel::Lemma);
        let premise = orbit_root(
            &mut builder,
            &mut checker,
            InputOccurrence::Assertion(assertion),
            root,
        );
        accept(&mut checker, derive(&mut builder, premise, path, term));
    }
    for (path, term) in [
        (&[][..], root),
        (&[2][..], q),
        (&[1, 2][..], q),
        (&[0][..], q),
        (&[1, 1, 0][..], p),
        (&[0, 0][..], p),
    ] {
        let (mut builder, mut checker) = start(&snapshot, UnsatEvidenceLevel::Lemma);
        let premise = orbit_root(
            &mut builder,
            &mut checker,
            InputOccurrence::Assertion(assertion),
            root,
        );
        assert_eq!(
            checker.submit(derive(&mut builder, premise, path, term)),
            CertificateOutcome::Rejected(CertificateError::InvalidConjunctElimination)
        );
    }
    for occurrence in [
        InputOccurrence::Assertion(other),
        InputOccurrence::Assumption(0),
    ] {
        let (mut builder, mut checker) = start(&snapshot, UnsatEvidenceLevel::Lemma);
        assert_eq!(
            checker.submit(builder.step(CertificateRule::OriginalRoot {
                occurrence,
                term: TermRef::Original(root),
            })),
            CertificateOutcome::Rejected(CertificateError::InvalidOriginalRoot)
        );
    }
    let (mut foreign_builder, mut foreign_checker) = start(&snapshot, UnsatEvidenceLevel::Lemma);
    let foreign = orbit_root(
        &mut foreign_builder,
        &mut foreign_checker,
        InputOccurrence::Assertion(assertion),
        root,
    );
    for (kind, expected) in [
        (0, CertificateError::DeletedPremise),
        (1, CertificateError::ForwardPremise),
        (2, CertificateError::CrossStreamPremise),
    ] {
        let (mut builder, mut checker) = start(&snapshot, UnsatEvidenceLevel::Lemma);
        let premise = match kind {
            0 => {
                let premise = orbit_root(
                    &mut builder,
                    &mut checker,
                    InputOccurrence::Assertion(assertion),
                    root,
                );
                accept(
                    &mut checker,
                    builder.step(CertificateRule::Delete {
                        steps: vec![premise].into_boxed_slice(),
                    }),
                );
                premise
            }
            1 => checker.future_handle_for_test(),
            _ => foreign,
        };
        assert_eq!(
            checker.submit(derive(&mut builder, premise, &[1, 0], q)),
            CertificateOutcome::Rejected(expected)
        );
    }
}

#[test]
fn conjunct_elimination_preserves_occurrence_scope_at_full_evidence() {
    let mut session = Session::new();
    let yes = session.construct(Operator::BoolConst(true), &[]).unwrap();
    let no = session.construct(Operator::BoolConst(false), &[]).unwrap();
    let root = session.construct(Operator::And, &[yes, no]).unwrap();
    let source = session.assert(root, None).unwrap();
    let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
    for include_source in [true, false] {
        let (mut builder, mut checker) = start(&snapshot, UnsatEvidenceLevel::Full);
        let premise = orbit_root(
            &mut builder,
            &mut checker,
            InputOccurrence::Assertion(source),
            root,
        );
        let conjunct = accept(
            &mut checker,
            builder.step(CertificateRule::ConjunctElimination {
                premise,
                path: Box::new([1]),
                term: TermRef::Original(no),
            }),
        );
        let (scope, guard) = builder.guarded_scope(
            if include_source {
                Box::new([source])
            } else {
                Box::new([])
            },
            Box::new([]),
        );
        accept(&mut checker, guard);
        let outcome = checker.submit(builder.step(CertificateRule::Rup {
            clause: positive_clause(&[no]),
            hints: Box::new([accepted_clause(conjunct, 0)]),
            scope,
        }));
        if include_source {
            assert!(matches!(outcome, CertificateOutcome::Accepted(_)));
        } else {
            assert_eq!(
                outcome,
                CertificateOutcome::Rejected(CertificateError::RupHintScopeMismatch)
            );
        }
    }
}

#[test]
fn qf_uf_orbit_distinct_checks_arguments_multiplicity_and_assumptions() {
    for fault in 0..5 {
        let (mut session, _, terms) = orbit_fixture(false, false);
        let [a, b, c] = [terms.a, terms.b, terms.c];
        let distinct_args = match fault {
            1 => vec![a, b, terms.x],
            2 => vec![a, a, c],
            4 => vec![a, b, terms.x, terms.y],
            _ => vec![a, b, c],
        };
        let distinct = session
            .construct(Operator::Distinct, &distinct_args)
            .unwrap();
        session.assert(distinct, None).unwrap();
        let assumptions = if fault == 3 { vec![terms.p] } else { vec![] };
        let snapshot = session
            .prepare_query(&assumptions, CheckLimits::default())
            .unwrap();
        let (mut builder, mut checker) = start(&snapshot, UnsatEvidenceLevel::Lemma);
        let premise = orbit_root(
            &mut builder,
            &mut checker,
            InputOccurrence::Assertion(terms.range_assertion),
            terms.range_x,
        );
        let block = builder.begin_qf_uf_orbit_block_v1();
        let mut step = builder.qf_uf_orbit_restriction_v1(
            block,
            0,
            orbit_permutation(terms),
            premise,
            TermRef::Original(terms.x),
            TermRef::Original(a),
            positive_clause(&[terms.equal_xa]),
        );
        if fault == 3 {
            let changed = session
                .prepare_query(&[terms.q], CheckLimits::default())
                .unwrap();
            let CertificateRule::QfUfOrbitRestrictionV1 { restriction, .. } = &mut step.rule else {
                unreachable!()
            };
            restriction.binding = CheckBinding::for_snapshot(&changed).unwrap();
        }
        let outcome = checker.submit(step);
        if matches!(fault, 0 | 2) {
            assert!(matches!(outcome, CertificateOutcome::Accepted(_)));
        } else {
            assert_eq!(
                outcome,
                CertificateOutcome::Rejected(if fault == 3 {
                    CertificateError::BindingMismatch
                } else {
                    CertificateError::InvalidSymmetryWitness
                })
            );
        }
    }
}

#[test]
fn qf_uf_orbit_restriction_rejects_fresh_candidate_alias_in_original_range() {
    for conjunct in [false, true] {
        for fresh_candidate in [false, true] {
            let (mut session, _, terms) = orbit_fixture(false, false);
            let conjunction = session
                .construct(Operator::And, &[terms.range_x, terms.range_y])
                .unwrap();
            let assertion = session.assert(conjunction, None).unwrap();
            let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
            let (mut builder, mut checker) = start(&snapshot, UnsatEvidenceLevel::Lemma);
            let x_range = orbit_root(
                &mut builder,
                &mut checker,
                InputOccurrence::Assertion(terms.range_assertion),
                terms.range_x,
            );
            let y_range = if conjunct {
                let root = orbit_root(
                    &mut builder,
                    &mut checker,
                    InputOccurrence::Assertion(assertion),
                    conjunction,
                );
                accept(
                    &mut checker,
                    builder.step(CertificateRule::ConjunctElimination {
                        premise: root,
                        path: vec![1].into_boxed_slice(),
                        term: TermRef::Original(terms.range_y),
                    }),
                )
            } else {
                orbit_root(
                    &mut builder,
                    &mut checker,
                    InputOccurrence::Assertion(terms.range_y_assertion),
                    terms.range_y,
                )
            };
            let data = snapshot.term(terms.y).unwrap();
            let (alias, step) = builder.fresh_term(data.sort, data.operator, Box::new([]));
            accept(&mut checker, step);
            let block = builder.begin_qf_uf_orbit_block_v1();
            let first = builder.qf_uf_orbit_restriction_v1(
                block,
                0,
                orbit_permutation(terms),
                x_range,
                TermRef::Original(terms.x),
                TermRef::Original(terms.a),
                positive_clause(&[terms.equal_xa]),
            );
            accept(&mut checker, first);
            let candidate = if fresh_candidate {
                TermRef::Fresh(alias)
            } else {
                TermRef::Original(terms.y)
            };
            let clause = [terms.a, terms.b]
                .map(|member| {
                    let (equality, step) = builder.fresh_term(
                        snapshot.bool_sort(),
                        Operator::Equal,
                        vec![candidate, TermRef::Original(member)].into_boxed_slice(),
                    );
                    accept(&mut checker, step);
                    Literal::positive(AtomRef::Term(TermRef::Fresh(equality)))
                })
                .into();
            let second = builder.qf_uf_orbit_restriction_v1(
                block,
                1,
                orbit_permutation(terms),
                y_range,
                candidate,
                TermRef::Original(terms.b),
                clause,
            );
            if fresh_candidate {
                assert_eq!(
                    checker.submit(second),
                    CertificateOutcome::Rejected(CertificateError::InvalidSymmetryWitness)
                );
            } else {
                accept(&mut checker, second);
            }
        }
    }
}

#[test]
fn qf_uf_orbit_restriction_rejects_retired_clause_alias_after_delete() {
    let (_session, snapshot, terms) = orbit_fixture(false, false);
    let (mut builder, mut checker) = start(&snapshot, UnsatEvidenceLevel::Lemma);
    let xr = orbit_root(
        &mut builder,
        &mut checker,
        InputOccurrence::Assertion(terms.range_assertion),
        terms.range_x,
    );
    let yr = orbit_root(
        &mut builder,
        &mut checker,
        InputOccurrence::Assertion(terms.range_y_assertion),
        terms.range_y,
    );
    let (alias, step) = builder.fresh_term(
        snapshot.bool_sort(),
        Operator::Equal,
        vec![TermRef::Original(terms.x), TermRef::Original(terms.a)].into_boxed_slice(),
    );
    let introduced = accept(&mut checker, step);
    let block = builder.begin_qf_uf_orbit_block_v1();
    let first = builder.qf_uf_orbit_restriction_v1(
        block,
        0,
        orbit_permutation(terms),
        xr,
        TermRef::Original(terms.x),
        TermRef::Original(terms.a),
        vec![Literal::positive(AtomRef::Term(TermRef::Fresh(alias)))].into_boxed_slice(),
    );
    accept(&mut checker, first);
    accept(
        &mut checker,
        builder.step(CertificateRule::Delete {
            steps: vec![introduced].into_boxed_slice(),
        }),
    );
    let second = builder.qf_uf_orbit_restriction_v1(
        block,
        1,
        orbit_permutation(terms),
        yr,
        TermRef::Original(terms.y),
        TermRef::Original(terms.b),
        positive_clause(&[terms.equal_ya, terms.equal_yb]),
    );
    assert_eq!(
        checker.submit(second),
        CertificateOutcome::Rejected(CertificateError::InvalidSymmetryWitness)
    );
}

#[test]
fn ordered_euf_checks_prefix_and_clause_binding() {
    let (_session, snapshot, terms) = euf_fixture();
    let node = |term| QfUfNode::Term(TermRef::Original(term));
    let literal = |term, positive| Literal {
        atom: AtomRef::Term(TermRef::Original(term)),
        positive,
    };
    let literals = vec![node(terms.equal_ab), node(terms.equal_ffa_ffb)];
    let clause = vec![
        literal(terms.equal_ab, false),
        literal(terms.equal_ffa_ffb, true),
    ]
    .into_boxed_slice();
    let first = QfUfOrderedStep::Congruence {
        left: node(terms.fa),
        right: node(terms.fb),
        swapped: false,
    };
    let second = QfUfOrderedStep::Congruence {
        left: node(terms.ffa),
        right: node(terms.ffb),
        swapped: false,
    };
    let check = |clause: Clause, literals: Vec<_>, steps: Vec<_>| {
        theory_outcome(
            &snapshot,
            clause,
            TheoryPayload::QfUfOrderedConflict {
                literals: literals.into_boxed_slice(),
                steps: steps.into_boxed_slice(),
            },
        )
    };
    assert!(matches!(
        check(
            clause.clone(),
            literals.clone(),
            vec![first.clone(), second.clone()]
        ),
        CertificateOutcome::Accepted(_)
    ));
    for steps in [
        vec![second.clone(), first.clone()],
        vec![first.clone()],
        vec![second],
        vec![],
        vec![QfUfOrderedStep::Congruence {
            left: node(terms.ga),
            right: node(terms.fb),
            swapped: false,
        }],
    ] {
        assert_eq!(
            check(clause.clone(), literals.clone(), steps),
            CertificateOutcome::Rejected(CertificateError::InvalidQfUfWitness)
        );
    }
    let changed = vec![
        literal(terms.equal_bc, false),
        literal(terms.equal_ffa_ffb, true),
    ]
    .into_boxed_slice();
    assert_eq!(
        check(changed, literals.clone(), vec![first.clone()]),
        CertificateOutcome::Rejected(CertificateError::InvalidQfUfWitness)
    );
    assert_eq!(
        check(
            clause.clone(),
            literals.iter().copied().rev().collect(),
            vec![first.clone()]
        ),
        CertificateOutcome::Rejected(CertificateError::InvalidQfUfWitness)
    );
    let changed_polarity = vec![
        literal(terms.equal_ab, true),
        literal(terms.equal_ffa_ffb, true),
    ]
    .into_boxed_slice();
    assert_eq!(
        check(changed_polarity, literals, vec![first]),
        CertificateOutcome::Rejected(CertificateError::InvalidQfUfWitness)
    );
}

#[test]
fn ordered_euf_boolean_equality_rules_are_checked() {
    let (_session, snapshot, terms) = euf_fixture();
    let node = |term| QfUfNode::Term(TermRef::Original(term));
    let eq = |a, b| {
        QfUfNode::Equality([
            QfUfTerm::Term(TermRef::Original(a)),
            QfUfTerm::Term(TermRef::Original(b)),
        ])
    };
    let clause = vec![
        Literal::negative(AtomRef::Term(TermRef::Original(terms.equal_ab))),
        Literal::positive(AtomRef::Term(TermRef::Original(terms.pb))),
        Literal::negative(AtomRef::Term(TermRef::Original(terms.pa))),
    ]
    .into_boxed_slice();
    let payload = |steps: Vec<_>| TheoryPayload::QfUfOrderedConflict {
        literals: vec![eq(terms.a, terms.b), node(terms.pb), node(terms.pa)].into_boxed_slice(),
        steps: steps.into_boxed_slice(),
    };
    let good = QfUfOrderedStep::Congruence {
        left: node(terms.pa),
        right: node(terms.pb),
        swapped: false,
    };
    assert!(matches!(
        theory_outcome(&snapshot, clause.clone(), payload(vec![good.clone()])),
        CertificateOutcome::Accepted(_)
    ));
    for invalid in [
        QfUfOrderedStep::EqualityTrue {
            node: eq(terms.a, terms.c),
        },
        QfUfOrderedStep::EqualityFalse {
            node: eq(terms.a, terms.b),
        },
        QfUfOrderedStep::EqualityArguments {
            node: eq(terms.a, terms.c),
        },
        QfUfOrderedStep::Congruence {
            left: node(terms.pa),
            right: node(terms.pb),
            swapped: true,
        },
    ] {
        assert_eq!(
            theory_outcome(
                &snapshot,
                clause.clone(),
                payload(vec![invalid, good.clone()])
            ),
            CertificateOutcome::Rejected(CertificateError::InvalidQfUfWitness)
        );
    }
    let (mut builder, mut checker) = start(&snapshot, UnsatEvidenceLevel::Lemma);
    assert!(matches!(
        checker.submit(builder.theory_lemma(clause.clone(), payload(vec![good]), ScopeId::FULL)),
        CertificateOutcome::Accepted(_)
    ));
    assert_eq!(
        checker.submit(builder.theory_lemma(clause, payload(vec![]), ScopeId::FULL)),
        CertificateOutcome::Rejected(CertificateError::InvalidQfUfWitness)
    );
}

#[test]
fn ordered_euf_clause_binding_and_state_attacks() {
    let mut session = Session::new();
    let sort = session.declare_sort("RevU").unwrap();
    let bool_sort = session.bool_sort();
    let d = |s: &mut Session, name: &str, args: &[crate::term::Sort], out| {
        s.declare(name, args, out).unwrap()
    };
    let ad = d(&mut session, "ra", &[], sort);
    let bd = d(&mut session, "rb", &[], sort);
    let cd = d(&mut session, "rc", &[], sort);
    let fd = d(&mut session, "rf", &[sort], sort);
    let gd = d(&mut session, "rg", &[sort], sort);
    let hd = d(&mut session, "rh", &[sort, sort], sort);
    let pd = d(&mut session, "rp", &[sort], bool_sort);
    let a = session.apply(ad, &[]).unwrap();
    let b = session.apply(bd, &[]).unwrap();
    let c = session.apply(cd, &[]).unwrap();
    let fa = session.apply(fd, &[a]).unwrap();
    let fb = session.apply(fd, &[b]).unwrap();
    let ga = session.apply(gd, &[a]).unwrap();
    let hab = session.apply(hd, &[a, b]).unwrap();
    let hba = session.apply(hd, &[b, a]).unwrap();
    let pa = session.apply(pd, &[a]).unwrap();
    let pb = session.apply(pd, &[b]).unwrap();
    let eq = |s: &mut Session, args: &[Term]| s.construct(Operator::Equal, args).unwrap();
    let eq_ab = eq(&mut session, &[a, b]);
    let eq_bc = eq(&mut session, &[b, c]);
    let eq_ac = eq(&mut session, &[a, c]);
    let eq_fafb = eq(&mut session, &[fa, fb]);
    let eq_gafb = eq(&mut session, &[ga, fb]);
    let eq_habhba = eq(&mut session, &[hab, hba]);
    let eq_papb = eq(&mut session, &[pa, pb]);
    let distinct_ab = session.construct(Operator::Distinct, &[a, b]).unwrap();
    let not_eq_ab = session.construct(Operator::Not, &[eq_ab]).unwrap();
    for root in [
        eq_ab,
        eq_bc,
        eq_ac,
        eq_fafb,
        eq_gafb,
        eq_habhba,
        eq_papb,
        distinct_ab,
        not_eq_ab,
        pa,
        pb,
    ] {
        session.assert(root, None).unwrap();
    }
    let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
    let n = |t: Term| QfUfNode::Term(TermRef::Original(t));
    let en = |x: Term, y: Term| {
        QfUfNode::Equality([
            QfUfTerm::Term(TermRef::Original(x)),
            QfUfTerm::Term(TermRef::Original(y)),
        ])
    };
    let lit = |t: Term, positive: bool| Literal {
        atom: AtomRef::Term(TermRef::Original(t)),
        positive,
    };
    let cong = |l: QfUfNode, r: QfUfNode, swapped: bool| QfUfOrderedStep::Congruence {
        left: l,
        right: r,
        swapped,
    };
    let ord =
        |lits: Vec<QfUfNode>, steps: Vec<QfUfOrderedStep>| TheoryPayload::QfUfOrderedConflict {
            literals: lits.into_boxed_slice(),
            steps: steps.into_boxed_slice(),
        };
    let run = |clause: Vec<Literal>, lits: Vec<QfUfNode>, steps: Vec<QfUfOrderedStep>| {
        matches!(
            theory_outcome(&snapshot, clause.into_boxed_slice(), ord(lits, steps)),
            CertificateOutcome::Accepted(_)
        )
    };
    let mut failures = Vec::new();
    let mut expect = |name: &str, accepted: bool, want: bool| {
        if accepted != want {
            failures.push(format!("{name}: accepted={accepted} want={want}"));
        }
    };
    expect(
        "S1 a=b -> fa=fb",
        run(
            vec![lit(eq_ab, false), lit(eq_fafb, true)],
            vec![n(eq_ab), n(eq_fafb)],
            vec![cong(n(fa), n(fb), false)],
        ),
        true,
    );
    expect(
        "S2 distinct false -> fa=fb",
        run(
            vec![lit(distinct_ab, true), lit(eq_fafb, true)],
            vec![en(a, b), n(eq_fafb)],
            vec![cong(n(fa), n(fb), false)],
        ),
        true,
    );
    expect(
        "S3 not(not a=b) -> fa=fb",
        run(
            vec![lit(not_eq_ab, true), lit(eq_fafb, true)],
            vec![n(eq_ab), n(eq_fafb)],
            vec![cong(n(fa), n(fb), false)],
        ),
        true,
    );
    expect(
        "S4 eq-congruence swapped",
        run(
            vec![lit(eq_ac, true), lit(eq_bc, false), lit(eq_ab, false)],
            vec![en(a, c), en(c, b), en(a, b)],
            vec![cong(en(a, c), en(c, b), true)],
        ),
        true,
    );
    expect(
        "S5 bool equality args",
        run(
            vec![lit(pa, false), lit(eq_papb, false), lit(pb, true)],
            vec![n(pa), n(eq_papb), n(pb)],
            vec![QfUfOrderedStep::EqualityArguments { node: n(eq_papb) }],
        ),
        true,
    );
    expect(
        "X1 missing premise",
        run(
            vec![lit(eq_fafb, true)],
            vec![n(eq_fafb)],
            vec![cong(n(fa), n(fb), false)],
        ),
        false,
    );
    expect(
        "X2 wrong premise",
        run(
            vec![lit(eq_bc, false), lit(eq_fafb, true)],
            vec![n(eq_bc), n(eq_fafb)],
            vec![cong(n(fa), n(fb), false)],
        ),
        false,
    );
    expect(
        "X3 mislabelled literal node",
        run(
            vec![lit(eq_bc, false), lit(eq_fafb, true)],
            vec![en(a, b), n(eq_fafb)],
            vec![cong(n(fa), n(fb), false)],
        ),
        false,
    );
    expect(
        "X4 flipped premise polarity",
        run(
            vec![lit(eq_ab, true), lit(eq_fafb, true)],
            vec![n(eq_ab), n(eq_fafb)],
            vec![cong(n(fa), n(fb), false)],
        ),
        false,
    );
    expect(
        "X5 cross-declaration congruence",
        run(
            vec![lit(eq_ab, false), lit(eq_gafb, true)],
            vec![n(eq_ab), n(eq_gafb)],
            vec![cong(n(ga), n(fb), false)],
        ),
        false,
    );
    expect(
        "X6 argument mismatch",
        run(
            vec![lit(eq_ac, false), lit(eq_habhba, true)],
            vec![n(eq_ac), n(eq_habhba)],
            vec![cong(n(hab), n(hba), false)],
        ),
        false,
    );
    expect(
        "X7 swapped term congruence",
        run(
            vec![lit(eq_habhba, true)],
            vec![n(eq_habhba)],
            vec![cong(n(hab), n(hba), true)],
        ),
        false,
    );
    expect(
        "X8 eq-congruence unproved args",
        run(
            vec![lit(eq_ac, true), lit(eq_bc, false)],
            vec![en(a, c), en(b, c)],
            vec![cong(en(a, c), en(b, c), false)],
        ),
        false,
    );
    expect(
        "X9 eq-congruence second arg unproved",
        run(
            vec![lit(eq_ac, true), lit(eq_ab, false)],
            vec![en(a, c), en(a, b)],
            vec![cong(en(a, c), en(a, b), false)],
        ),
        false,
    );
    expect(
        "X10 distinct polarity",
        run(
            vec![lit(distinct_ab, false), lit(eq_fafb, true)],
            vec![en(a, b), n(eq_fafb)],
            vec![cong(n(fa), n(fb), false)],
        ),
        false,
    );
    expect(
        "X11 distinct as equality term",
        run(
            vec![lit(distinct_ab, false), lit(eq_fafb, true)],
            vec![n(distinct_ab), n(eq_fafb)],
            vec![
                QfUfOrderedStep::EqualityArguments {
                    node: n(distinct_ab),
                },
                cong(n(fa), n(fb), false),
            ],
        ),
        false,
    );
    expect(
        "X13 not polarity",
        run(
            vec![lit(not_eq_ab, false), lit(eq_fafb, true)],
            vec![n(eq_ab), n(eq_fafb)],
            vec![cong(n(fa), n(fb), false)],
        ),
        false,
    );
    expect(
        "X17 equality true unproved",
        run(
            vec![lit(pa, false), lit(eq_papb, true)],
            vec![n(pa), n(eq_papb)],
            vec![QfUfOrderedStep::EqualityTrue { node: n(eq_papb) }],
        ),
        false,
    );
    expect(
        "X18 equality arguments unproved",
        run(
            vec![lit(eq_ab, true), lit(eq_fafb, true)],
            vec![n(eq_ab), n(eq_fafb)],
            vec![
                QfUfOrderedStep::EqualityArguments { node: n(eq_ab) },
                cong(n(fa), n(fb), false),
            ],
        ),
        false,
    );
    expect(
        "X19 equality false unproved",
        run(
            vec![lit(pa, false), lit(eq_papb, false)],
            vec![n(pa), n(eq_papb)],
            vec![QfUfOrderedStep::EqualityFalse { node: n(eq_papb) }],
        ),
        false,
    );
    expect(
        "X20 extra literal",
        run(
            vec![lit(eq_ab, false), lit(eq_fafb, true)],
            vec![n(eq_ab), n(eq_fafb), n(eq_ab)],
            vec![cong(n(fa), n(fb), false)],
        ),
        false,
    );
    let l1 = (
        vec![lit(eq_ab, false), lit(eq_fafb, true)],
        vec![n(eq_ab), n(eq_fafb)],
        vec![cong(n(fa), n(fb), false)],
    );
    let attacks = [
        (
            "C2 stale disequality",
            (
                vec![lit(eq_ab, false), lit(eq_bc, true)],
                vec![n(eq_ab), n(eq_bc)],
                vec![cong(n(fa), n(fb), false)],
            ),
        ),
        (
            "C3 stale merge",
            (
                vec![lit(eq_fafb, true)],
                vec![n(eq_fafb)],
                vec![cong(n(fa), n(fb), false)],
            ),
        ),
        (
            "C5 stale literal truth",
            (
                vec![lit(eq_bc, true), lit(eq_fafb, true)],
                vec![n(eq_bc), n(eq_fafb)],
                vec![
                    QfUfOrderedStep::EqualityArguments { node: n(eq_ab) },
                    cong(n(fa), n(fb), false),
                ],
            ),
        ),
    ];
    for (name, attack) in attacks {
        let (mut builder, mut checker) = start(&snapshot, UnsatEvidenceLevel::Lemma);
        let mut submit =
            |(clause, lits, steps): (Vec<Literal>, Vec<QfUfNode>, Vec<QfUfOrderedStep>)| {
                matches!(
                    checker.submit(builder.theory_lemma(
                        clause.into_boxed_slice(),
                        ord(lits, steps),
                        ScopeId::FULL
                    )),
                    CertificateOutcome::Accepted(_)
                )
            };
        let first = submit(l1.clone());
        let second = submit(attack);
        expect(&format!("{name} (prefix)"), first, true);
        expect(name, second, false);
    }
    assert!(failures.is_empty(), "{failures:#?}");
}

#[test]
fn ordered_euf_rejects_non_equality_literal_bindings() {
    let mut session = Session::new();
    let sort = session.declare_sort("BinU").unwrap();
    let bool_sort = session.bool_sort();
    let ad = session.declare("ba", &[], sort).unwrap();
    let bd = session.declare("bb", &[], sort).unwrap();
    let fd = session.declare("bf", &[sort], sort).unwrap();
    let qd = session.declare("bq", &[sort, sort], bool_sort).unwrap();
    let pd = session.declare("bp", &[], bool_sort).unwrap();
    let rd = session.declare("br", &[], bool_sort).unwrap();
    let a = session.apply(ad, &[]).unwrap();
    let b = session.apply(bd, &[]).unwrap();
    let fa = session.apply(fd, &[a]).unwrap();
    let fb = session.apply(fd, &[b]).unwrap();
    let qab = session.apply(qd, &[a, b]).unwrap();
    let p = session.apply(pd, &[]).unwrap();
    let r = session.apply(rd, &[]).unwrap();
    let xor_pr = session.construct(Operator::Xor, &[p, r]).unwrap();
    let eq_fafb = session.construct(Operator::Equal, &[fa, fb]).unwrap();
    for root in [qab, eq_fafb, xor_pr] {
        session.assert(root, None).unwrap();
    }
    let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
    let n = |t: Term| QfUfNode::Term(TermRef::Original(t));
    let en = |x: Term, y: Term| {
        QfUfNode::Equality([
            QfUfTerm::Term(TermRef::Original(x)),
            QfUfTerm::Term(TermRef::Original(y)),
        ])
    };
    let lit = |t: Term, positive: bool| Literal {
        atom: AtomRef::Term(TermRef::Original(t)),
        positive,
    };
    let mut failures = Vec::new();
    let x21 = theory_outcome(
        &snapshot,
        vec![lit(qab, false), lit(eq_fafb, true)].into_boxed_slice(),
        TheoryPayload::QfUfOrderedConflict {
            literals: vec![en(a, b), n(eq_fafb)].into_boxed_slice(),
            steps: vec![QfUfOrderedStep::Congruence {
                left: n(fa),
                right: n(fb),
                swapped: false,
            }]
            .into_boxed_slice(),
        },
    );
    if matches!(x21, CertificateOutcome::Accepted(_)) {
        failures.push("X21 binary predicate bound as equality: accepted");
    }
    let x22 = theory_outcome(
        &snapshot,
        vec![lit(xor_pr, true), lit(p, true), lit(r, true)].into_boxed_slice(),
        TheoryPayload::QfUfOrderedConflict {
            literals: vec![en(p, r), n(p), n(r)].into_boxed_slice(),
            steps: Box::new([]),
        },
    );
    if matches!(x22, CertificateOutcome::Accepted(_)) {
        failures.push("X22 xor bound as equality: accepted");
    }
    assert!(failures.is_empty(), "{failures:#?}");
}

#[test]
fn ordered_euf_rejects_nary_equality_literal_bindings() {
    let mut session = Session::new();
    let sort = session.declare_sort("NaryU").unwrap();
    let ad = session.declare("na", &[], sort).unwrap();
    let bd = session.declare("nb", &[], sort).unwrap();
    let cd = session.declare("nc", &[], sort).unwrap();
    let fd = session.declare("nf", &[sort], sort).unwrap();
    let a = session.apply(ad, &[]).unwrap();
    let b = session.apply(bd, &[]).unwrap();
    let c = session.apply(cd, &[]).unwrap();
    let fa = session.apply(fd, &[a]).unwrap();
    let fb = session.apply(fd, &[b]).unwrap();
    let distinct_abc = session.construct(Operator::Distinct, &[a, b, c]).unwrap();
    let eq_fafb = session.construct(Operator::Equal, &[fa, fb]).unwrap();
    let eq_ab = session.construct(Operator::Equal, &[a, b]).unwrap();
    let eq3 = session.construct(Operator::Equal, &[a, b, c]);
    let mut roots = vec![distinct_abc, eq_fafb, eq_ab];
    if let Ok(eq3) = eq3 {
        roots.push(eq3);
    }
    for root in roots {
        session.assert(root, None).unwrap();
    }
    let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
    let n = |t: Term| QfUfNode::Term(TermRef::Original(t));
    let en = |x: Term, y: Term| {
        QfUfNode::Equality([
            QfUfTerm::Term(TermRef::Original(x)),
            QfUfTerm::Term(TermRef::Original(y)),
        ])
    };
    let lit = |t: Term, positive: bool| Literal {
        atom: AtomRef::Term(TermRef::Original(t)),
        positive,
    };
    let mut failures = Vec::new();
    let x23 = theory_outcome(
        &snapshot,
        vec![lit(distinct_abc, true), lit(eq_fafb, true)].into_boxed_slice(),
        TheoryPayload::QfUfOrderedConflict {
            literals: vec![en(a, b), n(eq_fafb)].into_boxed_slice(),
            steps: vec![QfUfOrderedStep::Congruence {
                left: n(fa),
                right: n(fb),
                swapped: false,
            }]
            .into_boxed_slice(),
        },
    );
    if matches!(x23, CertificateOutcome::Accepted(_)) {
        failures.push("X23 ternary distinct bound as binary equality: accepted");
    }
    if let Ok(eq3) = eq3 {
        let x24 = theory_outcome(
            &snapshot,
            vec![lit(eq_ab, false), lit(eq3, true)].into_boxed_slice(),
            TheoryPayload::QfUfOrderedConflict {
                literals: vec![n(eq_ab), n(eq3)].into_boxed_slice(),
                steps: Box::new([]),
            },
        );
        if matches!(x24, CertificateOutcome::Accepted(_)) {
            failures.push("X24 ternary equality read as binary: accepted");
        }
    }
    assert!(failures.is_empty(), "{failures:#?}");
}

#[test]
fn rup_preserves_distinct_proxies_bound_to_one_term() {
    let mut session = Session::new();
    let declaration = session
        .declare("proxy-p", &[], session.bool_sort())
        .unwrap();
    let p = session.apply(declaration, &[]).unwrap();
    let assertion = session.assert(p, None).unwrap();
    let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
    let (mut builder, mut checker) = start(&snapshot, UnsatEvidenceLevel::Full);
    let term = TermRef::Original(p);
    let lit = |variable, positive| SatLiteral { variable, positive };
    for variable in [0, 1] {
        accept(
            &mut checker,
            builder.step(CertificateRule::SatAtom { variable, term }),
        );
    }
    let proxy = accept(
        &mut checker,
        builder.step(CertificateRule::SatProxy {
            variable: 1,
            term,
            source: lit(0, true),
            clauses: vec![
                vec![lit(1, false), lit(0, true)].into_boxed_slice(),
                vec![lit(1, true), lit(0, false)].into_boxed_slice(),
            ]
            .into_boxed_slice(),
            scope: ScopeId::FULL,
        }),
    );
    let root = accept(
        &mut checker,
        builder.step(CertificateRule::SatRoot {
            occurrence: InputOccurrence::Assertion(assertion),
            clause: vec![lit(0, true)].into_boxed_slice(),
        }),
    );
    accept(
        &mut checker,
        builder.rup(
            vec![Literal::positive(AtomRef::SatVariable(1))].into_boxed_slice(),
            vec![
                AcceptedClauseId::new(root, 0),
                AcceptedClauseId::new(proxy, 1),
            ]
            .into_boxed_slice(),
            ScopeId::FULL,
        ),
    );
    assert_eq!(
        checker.submit(builder.rup(
            vec![Literal::positive(AtomRef::SatVariable(2))].into_boxed_slice(),
            vec![AcceptedClauseId::new(root, 0)].into_boxed_slice(),
            ScopeId::FULL,
        )),
        CertificateOutcome::Rejected(CertificateError::InvalidRupClause)
    );
}

#[test]
fn signed_boolean_alias_clause_adversaries() {
    let mut session = Session::new();
    let pd = session
        .declare("review-p", &[], session.bool_sort())
        .unwrap();
    let qd = session
        .declare("review-q", &[], session.bool_sort())
        .unwrap();
    let p = session.apply(pd, &[]).unwrap();
    let q = session.apply(qd, &[]).unwrap();
    let np = session.construct(Operator::Not, &[p]).unwrap();
    let truth = session.bool_const(true).unwrap();
    let falsity = session.bool_const(false).unwrap();
    let equations = [p, np].map(|node| {
        [truth, falsity].map(|value| session.construct(Operator::Equal, &[node, value]).unwrap())
    });
    for eq in equations.iter().flatten() {
        session.assert(*eq, None).unwrap();
    }
    session.assert(q, None).unwrap();
    let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();

    for level in [UnsatEvidenceLevel::Full, UnsatEvidenceLevel::Lemma] {
        for (node_index, node) in [p, np].into_iter().enumerate() {
            for positive in [false, true] {
                for claimed in [false, true] {
                    for (atom, atom_negated, same_variable) in [
                        (AtomRef::SatVariable(0), false, true),
                        (AtomRef::SatVariable(1), false, false),
                        (AtomRef::SatVariable(99), false, false),
                        (AtomRef::Term(TermRef::Original(p)), false, true),
                        (AtomRef::Term(TermRef::Original(np)), true, true),
                        (AtomRef::Term(TermRef::Original(q)), false, false),
                    ] {
                        let expected = ((node_index == 1) != atom_negated) == positive;
                        let (mut builder, mut checker) = start(&snapshot, level);
                        for (variable, term) in [(0, p), (1, q)] {
                            accept(
                                &mut checker,
                                builder.step(CertificateRule::SatAtom {
                                    variable,
                                    term: TermRef::Original(term),
                                }),
                            );
                        }
                        accept(
                            &mut checker,
                            builder.step(CertificateRule::SatLiteralAlias {
                                term: TermRef::Original(np),
                                literal: SatLiteral {
                                    variable: 0,
                                    positive: false,
                                },
                            }),
                        );
                        let equation = equations[node_index][usize::from(!claimed)];
                        accept(
                            &mut checker,
                            builder.step(CertificateRule::SatAtom {
                                variable: 2,
                                term: TermRef::Original(equation),
                            }),
                        );
                        let clause = vec![
                            Literal { atom, positive },
                            Literal::positive(AtomRef::SatVariable(2)),
                        ]
                        .into_boxed_slice();
                        let payload = TheoryPayload::QfUfOrderedConflict {
                            literals: vec![
                                QfUfNode::Term(TermRef::Original(node)),
                                QfUfNode::Term(TermRef::Original(equation)),
                            ]
                            .into_boxed_slice(),
                            steps: vec![QfUfOrderedStep::EqualityTrue {
                                node: QfUfNode::Term(TermRef::Original(equation)),
                            }]
                            .into_boxed_slice(),
                        };
                        let outcome =
                            checker.submit(builder.theory_lemma(clause, payload, ScopeId::FULL));
                        let ok = same_variable && expected == claimed;
                        assert_eq!(matches!(outcome,CertificateOutcome::Accepted(_)),ok,"{level:?} node={node_index} sign={positive} atom={atom:?} claimed={claimed}: {outcome:?}");
                    }
                }
            }
        }
    }
}

#[test]
fn sat_alias_admission_requires_exact_signed_variable() {
    let mut session = Session::new();
    let pd = session
        .declare("review-admit-p", &[], session.bool_sort())
        .unwrap();
    let qd = session
        .declare("review-admit-q", &[], session.bool_sort())
        .unwrap();
    let p = session.apply(pd, &[]).unwrap();
    let q = session.apply(qd, &[]).unwrap();
    let np = session.construct(Operator::Not, &[p]).unwrap();
    session.assert(np, None).unwrap();
    session.assert(q, None).unwrap();
    let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
    for level in [UnsatEvidenceLevel::Full, UnsatEvidenceLevel::Lemma] {
        for (variable, positive, ok) in [
            (0, false, true),
            (0, true, false),
            (1, false, false),
            (99, false, false),
        ] {
            let (mut builder, mut checker) = start(&snapshot, level);
            for (variable, term) in [(0, p), (1, q)] {
                accept(
                    &mut checker,
                    builder.step(CertificateRule::SatAtom {
                        variable,
                        term: TermRef::Original(term),
                    }),
                );
            }
            let outcome = checker.submit(builder.step(CertificateRule::SatLiteralAlias {
                term: TermRef::Original(np),
                literal: SatLiteral { variable, positive },
            }));
            assert_eq!(
                matches!(outcome, CertificateOutcome::Accepted(_)),
                ok,
                "{level:?} {variable} {positive}: {outcome:?}"
            );
        }
    }
}

#[test]
fn qf_uf_orbit_rup_requires_exact_sat_identity() {
    for mutation in 0..7 {
        let (_session, snapshot, terms) = orbit_fixture(false, false);
        let (mut builder, mut checker) = start(&snapshot, UnsatEvidenceLevel::Full);
        for (variable, term) in [(0, terms.equal_xa), (1, terms.equal_xb)] {
            accept(
                &mut checker,
                builder.step(CertificateRule::SatAtom {
                    variable,
                    term: TermRef::Original(term),
                }),
            );
        }
        let range = orbit_root(
            &mut builder,
            &mut checker,
            InputOccurrence::Assertion(terms.range_assertion),
            terms.range_x,
        );
        let block = builder.begin_qf_uf_orbit_block_v1();
        let mut clause = positive_clause(&[terms.equal_xa]);
        if mutation == 4 {
            clause[0].positive = false;
        }
        if mutation == 5 {
            clause = positive_clause(&[terms.equal_xb]);
        }
        if mutation == 6 {
            clause[0].atom = AtomRef::SatVariable(0);
        }
        let step = builder.qf_uf_orbit_restriction_v1(
            block,
            0,
            orbit_permutation(terms),
            range,
            TermRef::Original(terms.x),
            TermRef::Original(terms.a),
            clause,
        );
        let outcome = checker.submit(step);
        if mutation >= 4 {
            assert!(
                matches!(outcome, CertificateOutcome::Rejected(_)),
                "semantic mutation {mutation}: {outcome:?}"
            );
            continue;
        }
        let CertificateOutcome::Accepted(handle) = outcome else {
            panic!("{outcome:?}")
        };
        let (variable, positive) = match mutation {
            0 => (0, true),
            1 => (0, false),
            2 => (1, true),
            _ => (99, true),
        };
        let outcome = checker.submit(
            builder.rup(
                vec![Literal {
                    atom: AtomRef::SatVariable(variable),
                    positive,
                }]
                .into_boxed_slice(),
                vec![AcceptedClauseId::new(handle, 0)].into_boxed_slice(),
                ScopeId::FULL,
            ),
        );
        assert_eq!(
            matches!(outcome, CertificateOutcome::Accepted(_)),
            mutation == 0,
            "RUP mutation {mutation}: {outcome:?}"
        );
    }
}

#[test]
fn negative_boolean_alias_rejects_false_lemma_both_modes() {
    let mut session = Session::new();
    let pd = session
        .declare("review-false-p", &[], session.bool_sort())
        .unwrap();
    let p = session.apply(pd, &[]).unwrap();
    let np = session.construct(Operator::Not, &[p]).unwrap();
    let truth = session.bool_const(true).unwrap();
    let eq = session.construct(Operator::Equal, &[np, truth]).unwrap();
    let neq = session.construct(Operator::Not, &[eq]).unwrap();
    let taut = session.construct(Operator::Or, &[eq, neq]).unwrap();
    session.assert(taut, None).unwrap();
    session.assert(p, None).unwrap();
    let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
    let mut accepted = Vec::new();
    for level in [UnsatEvidenceLevel::Full, UnsatEvidenceLevel::Lemma] {
        let (mut builder, mut checker) = start(&snapshot, level);
        for (variable, term) in [(0, p), (1, eq)] {
            accept(
                &mut checker,
                builder.step(CertificateRule::SatAtom {
                    variable,
                    term: TermRef::Original(term),
                }),
            );
        }
        accept(
            &mut checker,
            builder.step(CertificateRule::SatLiteralAlias {
                term: TermRef::Original(np),
                literal: SatLiteral {
                    variable: 0,
                    positive: false,
                },
            }),
        );
        let outcome = checker.submit(
            builder.theory_lemma(
                vec![
                    Literal::negative(AtomRef::SatVariable(0)),
                    Literal::positive(AtomRef::SatVariable(1)),
                ]
                .into_boxed_slice(),
                TheoryPayload::QfUfOrderedConflict {
                    literals: vec![
                        QfUfNode::Term(TermRef::Original(np)),
                        QfUfNode::Term(TermRef::Original(eq)),
                    ]
                    .into_boxed_slice(),
                    steps: vec![QfUfOrderedStep::EqualityTrue {
                        node: QfUfNode::Term(TermRef::Original(eq)),
                    }]
                    .into_boxed_slice(),
                },
                ScopeId::FULL,
            ),
        );
        accepted.push(matches!(outcome, CertificateOutcome::Accepted(_)));
    }
    assert_eq!(accepted, vec![false, false]);
}

#[test]
fn ordered_euf_folded_ite_congruence_checks_bindings() {
    let mut session = Session::new();
    let sort = session.declare_sort("U").unwrap();
    let bool_sort = session.bool_sort();
    let mut atoms = Vec::new();
    for name in ["p", "q", "r", "s"] {
        let declaration = session.declare(name, &[], bool_sort).unwrap();
        atoms.push(session.apply(declaration, &[]).unwrap());
    }
    let [p, q, r, s] = atoms.clone().try_into().unwrap();
    let h = session.declare("h", &[bool_sort, bool_sort], sort).unwrap();
    let k = session.declare("k", &[bool_sort, bool_sort], sort).unwrap();
    let hpr = session.apply(h, &[p, r]).unwrap();
    let hqr = session.apply(h, &[q, r]).unwrap();
    let hqs = session.apply(h, &[q, s]).unwrap();
    let hrq = session.apply(h, &[r, q]).unwrap();
    let kqr = session.apply(k, &[q, r]).unwrap();
    let truth = session.bool_const(true).unwrap();
    let falsity = session.bool_const(false).unwrap();
    let eq_pq = session.construct(Operator::Equal, &[p, q]).unwrap();
    let ite =
        |session: &mut Session, c, a, b| session.construct(Operator::Ite, &[c, a, b]).unwrap();
    let true_fold = ite(&mut session, truth, hpr, hqs);
    let false_fold = ite(&mut session, falsity, hqs, hpr);
    let equal_fold = ite(&mut session, p, hpr, hpr);
    let nested_fold = ite(&mut session, p, true_fold, hpr);
    let non_fold = ite(&mut session, p, hpr, hqs);
    let wrong_true = ite(&mut session, truth, hqs, hpr);
    let wrong_false = ite(&mut session, falsity, hpr, hqs);
    let boolean_ite = ite(&mut session, p, q, q);
    let mut cases = vec![
        (true_fold, hqr, true),
        (false_fold, hqr, true),
        (equal_fold, hqr, true),
        (nested_fold, hqr, true),
        (hqr, nested_fold, true),
        (nested_fold, false_fold, true),
        (nested_fold, hqs, false),
        (nested_fold, hrq, false),
        (nested_fold, kqr, false),
        (non_fold, hqr, false),
        (wrong_true, hqr, false),
        (wrong_false, hqr, false),
        (boolean_ite, q, false),
    ];
    let mut conclusions = Vec::new();
    for &(left, right, _) in &cases {
        let equality = session.construct(Operator::Equal, &[left, right]).unwrap();
        session.assert(equality, None).unwrap();
        conclusions.push(equality);
    }
    session.assert(eq_pq, None).unwrap();
    let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
    let mut alien = Session::new();
    let alien_sort = alien.declare_sort("U").unwrap();
    let alien_decl = alien.declare("alien", &[], alien_sort).unwrap();
    let alien_term = alien.apply(alien_decl, &[]).unwrap();
    cases.push((alien_term, hqr, false));
    conclusions.push(conclusions[0]);
    for (index, (&(left, right, accepted), &conclusion)) in
        cases.iter().zip(&conclusions).enumerate()
    {
        for wrong_binding in [false, true] {
            let (mut builder, mut checker) = default_encoding_prefix(&snapshot, &atoms);
            for (constant, positive) in [(truth, true), (falsity, false)] {
                accept(
                    &mut checker,
                    builder.step(CertificateRule::SatDefaultEncoding {
                        term: TermRef::Original(constant),
                        literal: SatLiteral {
                            variable: 0,
                            positive,
                        },
                        direction: DefinitionDirection::Both,
                        auxiliaries: Box::new([]),
                        clauses: Box::new([]),
                        scope: ScopeId::FULL,
                    }),
                );
            }
            let node = |term| QfUfNode::Term(TermRef::Original(term));
            let clause = vec![
                Literal::negative(AtomRef::Term(TermRef::Original(eq_pq))),
                Literal::positive(AtomRef::Term(TermRef::Original(conclusion))),
            ]
            .into_boxed_slice();
            let outcome = checker.submit(
                builder.step(CertificateRule::TheoryLemma {
                    clause,
                    payload: TheoryPayload::QfUfOrderedConflict {
                        literals: vec![
                            node(if wrong_binding { p } else { eq_pq }),
                            node(conclusion),
                        ]
                        .into_boxed_slice(),
                        steps: vec![QfUfOrderedStep::Congruence {
                            left: node(left),
                            right: node(right),
                            swapped: false,
                        }]
                        .into_boxed_slice(),
                    },
                    scope: ScopeId::FULL,
                }),
            );
            assert_eq!(
                matches!(outcome, CertificateOutcome::Accepted(_)),
                accepted && !wrong_binding,
                "case {index}, wrong_binding={wrong_binding}: {outcome:?}",
            );
        }
    }
}

#[test]
fn ordered_euf_folded_ite_requires_established_truth() {
    let mut session = Session::new();
    let sort = session.declare_sort("U").unwrap();
    let declaration = session.declare("a", &[], sort).unwrap();
    let a = session.apply(declaration, &[]).unwrap();
    let truth = session.bool_const(true).unwrap();
    let ite = session.construct(Operator::Ite, &[truth, a, a]).unwrap();
    let root = session.construct(Operator::Equal, &[ite, a]).unwrap();
    session.assert(root, None).unwrap();
    let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
    let (mut builder, mut checker) = start(&snapshot, UnsatEvidenceLevel::Full);
    accept(
        &mut checker,
        builder.step(CertificateRule::SatAtom {
            variable: 0,
            term: TermRef::Original(truth),
        }),
    );
    let node = |term| QfUfNode::Term(TermRef::Original(term));
    let outcome = checker.submit(
        builder.step(CertificateRule::TheoryLemma {
            clause: vec![Literal::positive(AtomRef::Term(TermRef::Original(root)))]
                .into_boxed_slice(),
            payload: TheoryPayload::QfUfOrderedConflict {
                literals: vec![node(root)].into_boxed_slice(),
                steps: vec![QfUfOrderedStep::Congruence {
                    left: node(ite),
                    right: node(a),
                    swapped: false,
                }]
                .into_boxed_slice(),
            },
            scope: ScopeId::FULL,
        }),
    );
    assert_eq!(
        outcome,
        CertificateOutcome::Rejected(CertificateError::InvalidDefinition)
    );
}

#[test]
fn ordered_semantic_identity_rejects_sign_declaration_and_branch_mutations() {
    let mut session = Session::new();
    let bool_sort = session.bool_sort();
    let sort = session.declare_sort("Review834U").unwrap();
    let pd = session.declare("review834-p", &[], bool_sort).unwrap();
    let qd = session.declare("review834-q", &[], bool_sort).unwrap();
    let p = session.apply(pd, &[]).unwrap();
    let q = session.apply(qd, &[]).unwrap();
    let not_p = session.construct(Operator::Not, &[p]).unwrap();
    let truth = session.bool_const(true).unwrap();
    let alias = session.construct(Operator::Equal, &[truth, p]).unwrap();
    let f = session.declare("review834-f", &[bool_sort], sort).unwrap();
    let g = session.declare("review834-g", &[bool_sort], sort).unwrap();
    let fp = session.apply(f, &[p]).unwrap();
    let fa = session.apply(f, &[alias]).unwrap();
    let fnp = session.apply(f, &[not_p]).unwrap();
    let fq = session.apply(f, &[q]).unwrap();
    let gp = session.apply(g, &[p]).unwrap();
    let yes = session.construct(Operator::Ite, &[truth, fa, fq]).unwrap();
    let no = session.construct(Operator::Ite, &[truth, fq, fa]).unwrap();
    let equal_branch = session.construct(Operator::Ite, &[q, fp, fa]).unwrap();
    let unequal_branch = session.construct(Operator::Ite, &[q, fp, fq]).unwrap();
    let cases = [
        (fa, true),
        (fnp, false),
        (fq, false),
        (gp, false),
        (yes, true),
        (no, false),
        (equal_branch, true),
        (unequal_branch, false),
    ];
    let mut roots = Vec::new();
    for &(target, _) in &cases {
        let root = session.construct(Operator::Equal, &[fp, target]).unwrap();
        session.assert(root, None).unwrap();
        roots.push(root);
    }
    let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
    for (index, ((_, expected), root)) in cases.into_iter().zip(roots).enumerate() {
        let (mut builder, mut checker) = default_encoding_prefix(&snapshot, &[p, q]);
        for (term, variable, positive, default) in [
            (truth, 0, true, true),
            (alias, 1, true, true),
            (not_p, 1, false, false),
        ] {
            let rule = if default {
                CertificateRule::SatDefaultEncoding {
                    term: TermRef::Original(term),
                    literal: SatLiteral { variable, positive },
                    direction: DefinitionDirection::Both,
                    auxiliaries: Box::new([]),
                    clauses: Box::new([]),
                    scope: ScopeId::FULL,
                }
            } else {
                CertificateRule::SatLiteralAlias {
                    term: TermRef::Original(term),
                    literal: SatLiteral { variable, positive },
                }
            };
            accept(&mut checker, builder.step(rule));
        }
        let node = QfUfNode::Term(TermRef::Original(root));
        let outcome = checker.submit(builder.theory_lemma(
            vec![Literal::positive(AtomRef::Term(TermRef::Original(root)))].into_boxed_slice(),
            TheoryPayload::QfUfOrderedConflict {
                literals: vec![node].into_boxed_slice(),
                steps: Box::new([]),
            },
            ScopeId::FULL,
        ));
        assert_eq!(
            matches!(outcome, CertificateOutcome::Accepted(_)),
            expected,
            "review case {index}: {outcome:?}"
        );
    }
}

#[test]
fn implied_nary_equality_checks_every_argument_and_source_polarity() {
    use crate::reader::{ReadOutcome, SExprReader};
    let mut session = Session::new();
    let mut reader = SExprReader::new("nary.smt2");
    reader.feed(b"(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-const c U)(declare-const d U)(assert (= a a b c))(assert (not (= a b c)))(assert (not (distinct a b c)))(assert (= a c))(assert (= a b))(assert (= a d))").unwrap();
    reader.finish();
    while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
        crate::command::execute(&mut session, form, CheckLimits::default()).unwrap();
    }
    let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
    let roots = [0, 1, 2].map(|i| snapshot.assertions()[i].id);
    let [equal_ac, equal_ab, equal_ad] = [3, 4, 5].map(|i| snapshot.assertions()[i].term);
    for (source, target, accepted) in [
        (roots[0], equal_ac, true),
        (roots[0], equal_ab, true),
        (roots[0], equal_ad, false),
        (roots[1], equal_ab, false),
        (roots[2], equal_ab, false),
    ] {
        let (mut builder, mut checker) = start(&snapshot, UnsatEvidenceLevel::Lemma);
        let outcome = checker.submit(builder.qf_uf_implied_equality(
            InputOccurrence::Assertion(source),
            true,
            TermRef::Original(target),
            ScopeId::FULL,
        ));
        if accepted {
            assert!(matches!(outcome, CertificateOutcome::Accepted(_)));
        } else {
            assert_eq!(
                outcome,
                CertificateOutcome::Rejected(CertificateError::InvalidImpliedEquality)
            );
        }
    }
}

struct FoldedUfFixture {
    session: Session,
    truth: Term,
    falsity: Term,
    p: Term,
    q: Term,
    not_q: Term,
    nnq: Term,
    a: Term,
    b: Term,
    c: Term,
    f: crate::term::Declaration,
    h: crate::term::Declaration,
    g: crate::term::Declaration,
}

fn folded_uf_fixture() -> FoldedUfFixture {
    let mut session = Session::new();
    let bool_sort = session.bool_sort();
    let u = session.declare_sort("FoldedUfFixtureU").unwrap();
    let v = session.declare_sort("FoldedUfFixtureV").unwrap();
    let constant = |session: &mut Session, name: &str, sort| {
        let d = session.declare(name, &[], sort).unwrap();
        session.apply(d, &[]).unwrap()
    };
    let p = constant(&mut session, "folded-p", bool_sort);
    let q = constant(&mut session, "folded-q", bool_sort);
    let a = constant(&mut session, "folded-a", u);
    let b = constant(&mut session, "folded-b", u);
    let c = constant(&mut session, "folded-c", u);
    let f = session.declare("folded-f", &[bool_sort], u).unwrap();
    let h = session.declare("folded-h", &[bool_sort], v).unwrap();
    let g = session.declare("folded-g", &[u], u).unwrap();
    let truth = session.bool_const(true).unwrap();
    let falsity = session.bool_const(false).unwrap();
    let not_q = session.construct(Operator::Not, &[q]).unwrap();
    let nnq = session.construct(Operator::Not, &[not_q]).unwrap();
    let pad = session
        .construct(Operator::Or, &[p, q, not_q, nnq, truth, falsity])
        .unwrap();
    session.assert(pad, None).unwrap();
    FoldedUfFixture {
        session,
        truth,
        falsity,
        p,
        q,
        not_q,
        nnq,
        a,
        b,
        c,
        f,
        h,
        g,
    }
}

fn checked_uf_fixture<'a>(
    snapshot: &'a QuerySnapshot,
    t: &FoldedUfFixture,
) -> (CertificateBuilder, CertificateChecker<'a>) {
    let (mut builder, mut checker) = default_encoding_prefix(snapshot, &[t.p, t.q]);
    for (term, positive) in [(t.truth, true), (t.falsity, false)] {
        accept(
            &mut checker,
            builder.step(CertificateRule::SatDefaultEncoding {
                term: TermRef::Original(term),
                literal: SatLiteral {
                    variable: 0,
                    positive,
                },
                direction: DefinitionDirection::Both,
                auxiliaries: Box::new([]),
                clauses: Box::new([]),
                scope: ScopeId::FULL,
            }),
        );
    }
    for (term, positive) in [(t.not_q, false), (t.nnq, true)] {
        accept(
            &mut checker,
            builder.step(CertificateRule::SatLiteralAlias {
                term: TermRef::Original(term),
                literal: SatLiteral {
                    variable: 2,
                    positive,
                },
            }),
        );
    }
    (builder, checker)
}

fn ordered_uf_lemma(
    builder: &mut CertificateBuilder,
    checker: &mut CertificateChecker<'_>,
    clause: Vec<Literal>,
    literals: Vec<QfUfNode>,
    steps: Vec<QfUfOrderedStep>,
) -> CertificateOutcome {
    checker.submit(builder.theory_lemma(
        clause.into_boxed_slice(),
        TheoryPayload::QfUfOrderedConflict {
            literals: literals.into_boxed_slice(),
            steps: steps.into_boxed_slice(),
        },
        ScopeId::FULL,
    ))
}

fn uf_node(term: Term) -> QfUfNode {
    QfUfNode::Term(TermRef::Original(term))
}

fn positive_uf_literal(term: Term) -> Literal {
    Literal::positive(AtomRef::Term(TermRef::Original(term)))
}

fn negative_uf_literal(term: Term) -> Literal {
    Literal::negative(AtomRef::Term(TermRef::Original(term)))
}

#[test]
fn ordered_ite_folding_requires_checked_constant_condition_or_equal_branches() {
    let mut t = folded_uf_fixture();
    let s = &mut t.session;
    let ite = |s: &mut Session, c, x, y| s.construct(Operator::Ite, &[c, x, y]).unwrap();
    let ite_q = ite(s, t.q, t.a, t.b);
    let ite_t = ite(s, t.truth, t.a, t.b);
    let ite_f = ite(s, t.falsity, t.a, t.b);
    let ite_qaa = ite(s, t.q, t.a, t.a);
    let fq = s.apply(t.f, &[t.q]).unwrap();
    let fnq = s.apply(t.f, &[t.not_q]).unwrap();
    let fnnq = s.apply(t.f, &[t.nnq]).unwrap();
    let fp = s.apply(t.f, &[t.p]).unwrap();
    let ite_sign = ite(s, t.p, fq, fnq);
    let ite_dbl = ite(s, t.p, fq, fnnq);
    let ite_pq = ite(s, t.q, fp, fq);
    let nest_good = ite(s, t.q, ite_t, t.a);
    let nest_bad = ite(s, t.q, ite_f, t.a);
    let g_ite_t = s.apply(t.g, &[ite_t]).unwrap();
    let g_ite_q = s.apply(t.g, &[ite_q]).unwrap();
    let ga = s.apply(t.g, &[t.a]).unwrap();
    let cases = [
        (ite_q, t.a, false),
        (ite_q, t.b, false),
        (ite_t, t.a, true),
        (ite_t, t.b, false),
        (ite_f, t.b, true),
        (ite_f, t.a, false),
        (ite_qaa, t.a, true),
        (ite_sign, fq, false),
        (ite_sign, fnq, false),
        (ite_dbl, fq, true),
        (ite_pq, fq, false),
        (ite_pq, fp, false),
        (nest_good, t.a, true),
        (nest_bad, t.a, false),
        (g_ite_t, ga, true),
        (g_ite_q, ga, false),
        (t.a, t.b, false),
        (fp, fq, false),
        (fq, fnnq, true),
        (fq, fnq, false),
    ];
    let mut roots = Vec::new();
    for &(x, y, _) in &cases {
        let root = s.construct(Operator::Equal, &[x, y]).unwrap();
        s.assert(root, None).unwrap();
        roots.push(root);
    }
    let snapshot = t
        .session
        .prepare_query(&[], CheckLimits::default())
        .unwrap();
    for (index, (&(_, _, expected), &root)) in cases.iter().zip(&roots).enumerate() {
        let (mut builder, mut checker) = checked_uf_fixture(&snapshot, &t);
        let outcome = ordered_uf_lemma(
            &mut builder,
            &mut checker,
            vec![positive_uf_literal(root)],
            vec![uf_node(root)],
            vec![],
        );
        assert_eq!(
            matches!(outcome, CertificateOutcome::Accepted(_)),
            expected,
            "ite case {index}: {outcome:?}"
        );
    }
}

#[test]
fn literal_binding_rejects_forged_equality_endpoints() {
    let mut t = folded_uf_fixture();
    let s = &mut t.session;
    let ite_t = s.construct(Operator::Ite, &[t.truth, t.a, t.b]).unwrap();
    let ite_f = s.construct(Operator::Ite, &[t.falsity, t.a, t.b]).unwrap();
    let ite_q = s.construct(Operator::Ite, &[t.q, t.a, t.b]).unwrap();
    let eq_ab = s.construct(Operator::Equal, &[t.a, t.b]).unwrap();
    let dis_ab = s.construct(Operator::Distinct, &[t.a, t.b]).unwrap();
    let eq_pq = s.construct(Operator::Equal, &[t.p, t.q]).unwrap();
    let fp = s.apply(t.f, &[t.p]).unwrap();
    let fq = s.apply(t.f, &[t.q]).unwrap();
    let hp = s.apply(t.h, &[t.p]).unwrap();
    let hq = s.apply(t.h, &[t.q]).unwrap();
    let eq_fpfq = s.construct(Operator::Equal, &[fp, fq]).unwrap();
    let eq_hphq = s.construct(Operator::Equal, &[hp, hq]).unwrap();
    for root in [ite_t, ite_f, ite_q] {
        let root = s.construct(Operator::Equal, &[root, t.c]).unwrap();
        s.assert(root, None).unwrap();
    }
    for root in [eq_ab, dis_ab, eq_pq, eq_fpfq, eq_hphq] {
        s.assert(root, None).unwrap();
    }
    let snapshot = t
        .session
        .prepare_query(&[], CheckLimits::default())
        .unwrap();
    let term = |x| QfUfTerm::Term(TermRef::Original(x));
    let equality = |x, y| QfUfNode::Equality([x, y]);
    let forged = [
        (positive_uf_literal(eq_ab), equality(term(t.c), term(t.c))),
        (positive_uf_literal(eq_ab), equality(term(t.a), term(t.a))),
        (positive_uf_literal(eq_ab), equality(term(t.b), term(t.b))),
        (
            positive_uf_literal(eq_ab),
            equality(term(ite_t), term(ite_t)),
        ),
        (
            positive_uf_literal(eq_ab),
            equality(term(ite_q), term(ite_q)),
        ),
        (positive_uf_literal(eq_ab), equality(term(t.a), term(ite_t))),
        (positive_uf_literal(eq_ab), equality(term(ite_f), term(t.a))),
        (positive_uf_literal(eq_ab), equality(term(ite_q), term(t.b))),
        (negative_uf_literal(dis_ab), equality(term(t.c), term(t.c))),
        (
            negative_uf_literal(dis_ab),
            equality(term(ite_t), term(t.a)),
        ),
        (
            positive_uf_literal(eq_pq),
            equality(QfUfTerm::Bool(true), QfUfTerm::Bool(true)),
        ),
        (positive_uf_literal(eq_pq), equality(term(t.p), term(t.p))),
        (positive_uf_literal(eq_pq), equality(term(t.nnq), term(t.q))),
        (positive_uf_literal(eq_pq), equality(term(t.p), term(t.nnq))),
        (positive_uf_literal(eq_fpfq), equality(term(hp), term(hq))),
        (positive_uf_literal(eq_fpfq), equality(term(fq), term(fq))),
        (positive_uf_literal(eq_hphq), equality(term(fp), term(fp))),
        (
            positive_uf_literal(eq_ab),
            equality(
                term(t.a),
                QfUfTerm::Term(TermRef::Fresh(FreshTermId::new(u32::MAX))),
            ),
        ),
    ];
    for (index, (literal, node)) in forged.into_iter().enumerate() {
        let (mut builder, mut checker) = checked_uf_fixture(&snapshot, &t);
        let outcome = ordered_uf_lemma(
            &mut builder,
            &mut checker,
            vec![literal],
            vec![node],
            vec![],
        );
        assert!(
            !matches!(outcome, CertificateOutcome::Accepted(_)),
            "forged binding {index} accepted"
        );
    }
    let valid = [
        (eq_ab, equality(term(ite_f), term(ite_t))),
        (eq_ab, equality(term(t.b), term(ite_t))),
    ];
    for (index, (atom, node)) in valid.into_iter().enumerate() {
        let (mut builder, mut checker) = checked_uf_fixture(&snapshot, &t);
        let outcome = ordered_uf_lemma(
            &mut builder,
            &mut checker,
            vec![positive_uf_literal(atom), negative_uf_literal(atom)],
            vec![node, uf_node(atom)],
            vec![],
        );
        assert!(
            matches!(outcome, CertificateOutcome::Accepted(_)),
            "valid binding {index}: {outcome:?}"
        );
    }
}

#[test]
fn semantic_equality_slots_do_not_conflate_signed_or_cross_sort_terms() {
    let mut t = folded_uf_fixture();
    let s = &mut t.session;
    let fq = s.apply(t.f, &[t.q]).unwrap();
    let fnq = s.apply(t.f, &[t.not_q]).unwrap();
    let fnnq = s.apply(t.f, &[t.nnq]).unwrap();
    let fp = s.apply(t.f, &[t.p]).unwrap();
    let e1 = s.construct(Operator::Equal, &[fq, t.a]).unwrap();
    let e2 = s.construct(Operator::Equal, &[fnnq, t.a]).unwrap();
    let e3 = s.construct(Operator::Equal, &[fnq, t.a]).unwrap();
    let e4 = s.construct(Operator::Equal, &[fp, t.a]).unwrap();
    let e5 = s.construct(Operator::Equal, &[t.a, fnnq]).unwrap();
    for root in [e1, e2, e3, e4, e5] {
        s.assert(root, None).unwrap();
    }
    let snapshot = t
        .session
        .prepare_query(&[], CheckLimits::default())
        .unwrap();
    for (other, expected) in [(e2, true), (e5, true), (e3, false), (e4, false)] {
        let (mut builder, mut checker) = checked_uf_fixture(&snapshot, &t);
        let outcome = ordered_uf_lemma(
            &mut builder,
            &mut checker,
            vec![negative_uf_literal(e1), positive_uf_literal(other)],
            vec![uf_node(e1), uf_node(other)],
            vec![],
        );
        assert_eq!(
            matches!(outcome, CertificateOutcome::Accepted(_)),
            expected,
            "slot case {other:?}: {outcome:?}"
        );
    }
}

#[test]
fn var_zero_bound_to_non_truth_atom_never_folds() {
    let mut t = folded_uf_fixture();
    let s = &mut t.session;
    let ite_p = s.construct(Operator::Ite, &[t.p, t.a, t.b]).unwrap();
    let root = s.construct(Operator::Equal, &[ite_p, t.a]).unwrap();
    let source = s.construct(Operator::Equal, &[ite_p, t.c]).unwrap();
    let target = s.construct(Operator::Equal, &[t.a, t.c]).unwrap();
    s.assert(root, None).unwrap();
    let source_id = s.assert(source, None).unwrap();
    s.assert(target, None).unwrap();
    let snapshot = t
        .session
        .prepare_query(&[], CheckLimits::default())
        .unwrap();
    for established in [false, true] {
        let (mut builder, mut checker) = start(&snapshot, UnsatEvidenceLevel::Full);
        accept(
            &mut checker,
            builder.step(CertificateRule::SatAtom {
                variable: 0,
                term: TermRef::Original(t.p),
            }),
        );
        if established {
            let outcome = checker.submit(
                builder.step(CertificateRule::SatDefinition {
                    variable: 0,
                    term: TermRef::Original(t.p),
                    direction: DefinitionDirection::Both,
                    auxiliaries: Box::new([]),
                    clauses: vec![vec![SatLiteral {
                        variable: 0,
                        positive: true,
                    }]
                    .into_boxed_slice()]
                    .into_boxed_slice(),
                    scope: ScopeId::FULL,
                }),
            );
            if !matches!(outcome, CertificateOutcome::Accepted(_)) {
                continue;
            }
        }
        let outcome = ordered_uf_lemma(
            &mut builder,
            &mut checker,
            vec![positive_uf_literal(root)],
            vec![uf_node(root)],
            vec![],
        );
        assert!(
            !matches!(outcome, CertificateOutcome::Accepted(_)),
            "var0 lemma established={established}: {outcome:?}"
        );
        let (mut builder, mut checker) = start(&snapshot, UnsatEvidenceLevel::Lemma);
        accept(
            &mut checker,
            builder.step(CertificateRule::SatAtom {
                variable: 0,
                term: TermRef::Original(t.p),
            }),
        );
        let outcome = checker.submit(builder.qf_uf_implied_equality(
            InputOccurrence::Assertion(source_id),
            true,
            TermRef::Original(target),
            ScopeId::FULL,
        ));
        assert!(
            !matches!(outcome, CertificateOutcome::Accepted(_)),
            "var0 implied: {outcome:?}"
        );
    }
}

#[test]
fn implied_equality_folding_respects_condition_branch_and_polarity() {
    let mut t = folded_uf_fixture();
    let s = &mut t.session;
    let ite = |s: &mut Session, c, x, y| s.construct(Operator::Ite, &[c, x, y]).unwrap();
    let ite_q = ite(s, t.q, t.a, t.b);
    let ite_t = ite(s, t.truth, t.a, t.b);
    let ite_f = ite(s, t.falsity, t.a, t.b);
    let fq = s.apply(t.f, &[t.q]).unwrap();
    let fnq = s.apply(t.f, &[t.not_q]).unwrap();
    let fnnq = s.apply(t.f, &[t.nnq]).unwrap();
    let ite_sign = ite(s, t.p, fq, fnq);
    let ite_dbl = ite(s, t.p, fq, fnnq);
    let eq = |s: &mut Session, x, y| s.construct(Operator::Equal, &[x, y]).unwrap();
    let r0 = eq(s, ite_q, t.c);
    let r1 = eq(s, ite_t, t.c);
    let r2 = eq(s, ite_f, t.c);
    let r3 = s.construct(Operator::Distinct, &[ite_t, t.c]).unwrap();
    let r4 = s.construct(Operator::Not, &[r3]).unwrap();
    let r5 = eq(s, ite_sign, t.c);
    let r6 = eq(s, ite_dbl, t.c);
    let r7 = s.construct(Operator::Not, &[r1]).unwrap();
    let ac = eq(s, t.a, t.c);
    let bc = eq(s, t.b, t.c);
    let qc = eq(s, ite_q, t.c);
    let fqc = eq(s, fq, t.c);
    let fnqc = eq(s, fnq, t.c);
    let ab = eq(s, t.a, t.b);
    let ite_t_a = eq(s, ite_t, t.a);
    let ite_q_a = eq(s, ite_q, t.a);
    let mut ids = Vec::new();
    for root in [r0, r1, r2, r3, r4, r5, r6, r7] {
        ids.push(s.assert(root, None).unwrap());
    }
    let disjunction = s
        .construct(Operator::Or, &[ac, bc, qc, fqc, fnqc, ab, ite_t_a, ite_q_a])
        .unwrap();
    s.assert(disjunction, None).unwrap();
    let snapshot = t
        .session
        .prepare_query(&[], CheckLimits::default())
        .unwrap();
    let cases = [
        (0, ac, false),
        (0, bc, false),
        (0, qc, true),
        (0, ite_q_a, false),
        (1, ac, true),
        (1, bc, false),
        (1, ab, false),
        (1, ite_t_a, true),
        (2, bc, true),
        (2, ac, false),
        (3, ac, false),
        (4, ac, true),
        (4, bc, false),
        (5, fqc, false),
        (5, fnqc, false),
        (6, fqc, true),
        (6, fnqc, false),
        (7, ac, false),
        (7, ab, false),
        (7, ite_t_a, true),
    ];
    for (index, &(source, target, expected)) in cases.iter().enumerate() {
        let (mut builder, mut checker) = checked_uf_fixture(&snapshot, &t);
        let outcome = checker.submit(builder.qf_uf_implied_equality(
            InputOccurrence::Assertion(ids[source]),
            true,
            TermRef::Original(target),
            ScopeId::FULL,
        ));
        if expected {
            assert!(
                matches!(outcome, CertificateOutcome::Accepted(_)),
                "implied case {index}: {outcome:?}"
            );
        } else {
            assert_eq!(
                outcome,
                CertificateOutcome::Rejected(CertificateError::InvalidImpliedEquality),
                "implied case {index}"
            );
        }
    }
    for &(source, target) in &[(1usize, ac), (2, bc), (4, ac)] {
        let (mut builder, mut checker) = start(&snapshot, UnsatEvidenceLevel::Lemma);
        let outcome = checker.submit(builder.qf_uf_implied_equality(
            InputOccurrence::Assertion(ids[source]),
            true,
            TermRef::Original(target),
            ScopeId::FULL,
        ));
        assert_eq!(
            outcome,
            CertificateOutcome::Rejected(CertificateError::InvalidImpliedEquality),
            "unestablished {source}"
        );
    }
}

#[test]
fn alien_and_unknown_non_boolean_nodes_reject() {
    let mut t = folded_uf_fixture();
    let s = &mut t.session;
    let eq_ab = s.construct(Operator::Equal, &[t.a, t.b]).unwrap();
    s.assert(eq_ab, None).unwrap();
    let snapshot = t
        .session
        .prepare_query(&[], CheckLimits::default())
        .unwrap();
    let alien = folded_uf_fixture();
    assert_eq!(alien.a.identity_key().3, t.a.identity_key().3);
    assert_ne!(alien.a.identity_key(), t.a.identity_key());
    for bogus in [
        TermRef::Original(alien.a),
        TermRef::Original(alien.b),
        TermRef::Fresh(FreshTermId::new(u32::MAX)),
        TermRef::Fresh(FreshTermId::new(0)),
    ] {
        for steps in [
            vec![QfUfOrderedStep::Congruence {
                left: QfUfNode::Term(bogus),
                right: uf_node(t.a),
                swapped: false,
            }],
            vec![QfUfOrderedStep::EqualityArguments {
                node: QfUfNode::Equality([
                    QfUfTerm::Term(bogus),
                    QfUfTerm::Term(TermRef::Original(t.a)),
                ]),
            }],
        ] {
            let (mut builder, mut checker) = checked_uf_fixture(&snapshot, &t);
            let outcome = ordered_uf_lemma(
                &mut builder,
                &mut checker,
                vec![positive_uf_literal(eq_ab)],
                vec![uf_node(eq_ab)],
                steps,
            );
            assert!(
                !matches!(outcome, CertificateOutcome::Accepted(_)),
                "alien {bogus:?}: {outcome:?}"
            );
        }
        let (mut builder, mut checker) = checked_uf_fixture(&snapshot, &t);
        let outcome = ordered_uf_lemma(
            &mut builder,
            &mut checker,
            vec![positive_uf_literal(eq_ab)],
            vec![QfUfNode::Equality([
                QfUfTerm::Term(bogus),
                QfUfTerm::Term(bogus),
            ])],
            vec![],
        );
        assert!(
            !matches!(outcome, CertificateOutcome::Accepted(_)),
            "alien literal {bogus:?}: {outcome:?}"
        );
    }
}

#[test]
fn boolean_nodes_fold_only_through_checked_truth() {
    let mut t = folded_uf_fixture();
    let s = &mut t.session;
    let not_f = s.construct(Operator::Not, &[t.falsity]).unwrap();
    let not_t = s.construct(Operator::Not, &[t.truth]).unwrap();
    let pad = s.construct(Operator::Or, &[not_f, not_t, t.p]).unwrap();
    s.assert(pad, None).unwrap();
    let snapshot = t
        .session
        .prepare_query(&[], CheckLimits::default())
        .unwrap();
    let cases = [
        (positive_uf_literal(not_f), not_f, true),
        (negative_uf_literal(not_f), not_f, false),
        (negative_uf_literal(not_t), not_t, true),
        (positive_uf_literal(not_t), not_t, false),
        (positive_uf_literal(t.p), t.p, false),
        (negative_uf_literal(t.p), t.p, false),
        (positive_uf_literal(t.not_q), t.not_q, false),
        (negative_uf_literal(t.nnq), t.nnq, false),
    ];
    for (index, (literal, term, expected)) in cases.into_iter().enumerate() {
        let (mut builder, mut checker) = checked_uf_fixture(&snapshot, &t);
        for (alias, positive) in [(not_f, true), (not_t, false)] {
            accept(
                &mut checker,
                builder.step(CertificateRule::SatLiteralAlias {
                    term: TermRef::Original(alias),
                    literal: SatLiteral {
                        variable: 0,
                        positive,
                    },
                }),
            );
        }
        let outcome = ordered_uf_lemma(
            &mut builder,
            &mut checker,
            vec![literal],
            vec![uf_node(term)],
            vec![],
        );
        assert_eq!(
            matches!(outcome, CertificateOutcome::Accepted(_)),
            expected,
            "boolean case {index}: {outcome:?}"
        );
    }
}

#[test]
fn literal_binding_fails_closed_on_identity_errors() {
    let mut t = folded_uf_fixture();
    let s = &mut t.session;
    let ite_t = s.construct(Operator::Ite, &[t.truth, t.a, t.b]).unwrap();
    let eq = s.construct(Operator::Equal, &[ite_t, t.b]).unwrap();
    s.assert(eq, None).unwrap();
    let snapshot = t
        .session
        .prepare_query(&[], CheckLimits::default())
        .unwrap();
    let term = |x| QfUfTerm::Term(TermRef::Original(x));
    for node in [
        QfUfNode::Equality([term(t.b), term(t.b)]),
        QfUfNode::Equality([term(t.a), term(t.a)]),
        QfUfNode::Equality([term(t.c), term(t.b)]),
    ] {
        let (mut builder, mut checker) = start(&snapshot, UnsatEvidenceLevel::Full);
        accept(
            &mut checker,
            builder.step(CertificateRule::SatAtom {
                variable: 0,
                term: TermRef::Original(t.truth),
            }),
        );
        let outcome = ordered_uf_lemma(
            &mut builder,
            &mut checker,
            vec![positive_uf_literal(eq)],
            vec![node],
            vec![],
        );
        assert!(
            !matches!(outcome, CertificateOutcome::Accepted(_)),
            "identity-error binding {node:?}: {outcome:?}"
        );
    }
}

#[test]
fn literal_binding_normalizes_checked_boolean_endpoints() {
    let mut t = folded_uf_fixture();
    let not_false = t.session.construct(Operator::Not, &[t.falsity]).unwrap();
    let not_true = t.session.construct(Operator::Not, &[t.truth]).unwrap();
    let roots = [t.truth, t.falsity].map(|value| {
        let root = t.session.construct(Operator::Equal, &[value, t.p]).unwrap();
        t.session.assert(root, None).unwrap();
        root
    });
    for alias in [not_false, not_true] {
        t.session.assert(alias, None).unwrap();
    }
    let snapshot = t
        .session
        .prepare_query(&[], CheckLimits::default())
        .unwrap();
    for (root, target) in roots.into_iter().zip([not_false, not_true]) {
        for swapped in [false, true] {
            let (mut builder, mut checker) = checked_uf_fixture(&snapshot, &t);
            for (term, positive) in [(not_false, true), (not_true, false)] {
                accept(
                    &mut checker,
                    builder.step(CertificateRule::SatLiteralAlias {
                        term: TermRef::Original(term),
                        literal: SatLiteral {
                            variable: 0,
                            positive,
                        },
                    }),
                );
            }
            let mut sides = [target, t.p].map(|term| QfUfTerm::Term(TermRef::Original(term)));
            if swapped {
                sides.reverse();
            }
            let outcome = ordered_uf_lemma(
                &mut builder,
                &mut checker,
                vec![positive_uf_literal(root), negative_uf_literal(root)],
                vec![QfUfNode::Equality(sides), uf_node(root)],
                vec![],
            );
            assert!(
                matches!(outcome, CertificateOutcome::Accepted(_)),
                "{outcome:?}"
            );
        }
    }
}

#[test]
fn sat_binding_registry_rejects_gaps_and_preserves_deleted_bindings() {
    let (_session, snapshot, terms) = fixture();
    for level in [UnsatEvidenceLevel::Lemma, UnsatEvidenceLevel::Full] {
        for variable in [1, 17, u32::MAX] {
            let (mut builder, mut checker) = start(&snapshot, level);
            let before = checker.emitted_step_count();
            assert_eq!(
                checker.submit(builder.step(CertificateRule::SatAtom {
                    variable,
                    term: TermRef::Original(terms.p),
                })),
                CertificateOutcome::Rejected(CertificateError::InvalidDefinition),
            );
            assert_eq!(checker.emitted_step_count(), before);
            assert_eq!(checker.live_step_count(), 0);
            assert_eq!(checker.certified_level(), None);
        }
        let (mut builder, mut checker) = start(&snapshot, level);
        let first = accept(
            &mut checker,
            builder.step(CertificateRule::SatAtom {
                variable: 0,
                term: TermRef::Original(terms.p),
            }),
        );
        accept(
            &mut checker,
            builder.step(CertificateRule::Delete {
                steps: Box::new([first]),
            }),
        );
        accept(
            &mut checker,
            builder.step(CertificateRule::SatAtom {
                variable: 1,
                term: TermRef::Original(terms.q),
            }),
        );
        accept(
            &mut checker,
            builder.step(CertificateRule::SatRoot {
                occurrence: InputOccurrence::Assertion(terms.p_assertion),
                clause: Box::new([SatLiteral {
                    variable: 0,
                    positive: true,
                }]),
            }),
        );
        assert_eq!(checker.live_step_count(), 2);
        assert_eq!(
            checker.submit(builder.step(CertificateRule::SatAtom {
                variable: 3,
                term: TermRef::Original(terms.equal_ab),
            })),
            CertificateOutcome::Rejected(CertificateError::InvalidDefinition)
        );
    }
}

#[test]
fn ordered_boolean_equalities_require_checked_signed_application_aliases() {
    for constant in [true, false] {
        for reversed in [false, true] {
            let mut t = folded_uf_fixture();
            let value = if constant { t.truth } else { t.falsity };
            let mut sides = [value, t.q];
            if reversed {
                sides.reverse();
            }
            let equality = t.session.construct(Operator::Equal, &sides).unwrap();
            let f_equal = t.session.apply(t.f, &[equality]).unwrap();
            let f_q = t.session.apply(t.f, &[t.q]).unwrap();
            let f_not_q = t.session.apply(t.f, &[t.not_q]).unwrap();
            let f_p = t.session.apply(t.f, &[t.p]).unwrap();
            let roots = [f_equal, f_q, f_not_q, f_p].map(|term| {
                let root = t.session.construct(Operator::Equal, &[term, t.a]).unwrap();
                t.session.assert(root, None).unwrap();
                root
            });
            let snapshot = t
                .session
                .prepare_query(&[], CheckLimits::default())
                .unwrap();
            for checked in [false, true] {
                for target in 1..4 {
                    let (mut builder, mut checker) = checked_uf_fixture(&snapshot, &t);
                    if checked {
                        accept(
                            &mut checker,
                            builder.step(CertificateRule::SatDefaultEncoding {
                                term: TermRef::Original(equality),
                                literal: SatLiteral {
                                    variable: 2,
                                    positive: constant,
                                },
                                direction: DefinitionDirection::Both,
                                auxiliaries: Box::new([]),
                                clauses: Box::new([]),
                                scope: ScopeId::FULL,
                            }),
                        );
                    }
                    let outcome = ordered_uf_lemma(
                        &mut builder,
                        &mut checker,
                        vec![
                            positive_uf_literal(roots[0]),
                            negative_uf_literal(roots[target]),
                        ],
                        vec![uf_node(roots[0]), uf_node(roots[target])],
                        vec![QfUfOrderedStep::Congruence {
                            left: uf_node(f_equal),
                            right: uf_node([f_equal, f_q, f_not_q, f_p][target]),
                            swapped: false,
                        }],
                    );
                    if checked && target == if constant { 1 } else { 2 } {
                        assert!(
                            matches!(outcome, CertificateOutcome::Accepted(_)),
                            "{constant} {reversed} {checked} {target}: {outcome:?}"
                        );
                    } else {
                        assert_eq!(
                            outcome,
                            CertificateOutcome::Rejected(CertificateError::InvalidQfUfWitness),
                            "{constant} {reversed} {checked} {target}"
                        );
                    }
                }
            }
            for (variable, positive) in [(2, !constant), (1, constant), (99, constant)] {
                let (mut builder, mut checker) = checked_uf_fixture(&snapshot, &t);
                let outcome = checker.submit(builder.step(CertificateRule::SatDefaultEncoding {
                    term: TermRef::Original(equality),
                    literal: SatLiteral { variable, positive },
                    direction: DefinitionDirection::Both,
                    auxiliaries: Box::new([]),
                    clauses: Box::new([]),
                    scope: ScopeId::FULL,
                }));
                assert_eq!(
                    outcome,
                    CertificateOutcome::Rejected(CertificateError::InvalidDefinition)
                );
            }
        }
    }
}

#[test]
fn lemma_clause_retirement_preserves_terminal_shape_and_deletion() {
    let (_session, snapshot, terms) = fixture();
    for case in 0..4 {
        let mut builder = CertificateBuilder::new(&snapshot).unwrap();
        let mut checker =
            CertificateChecker::new_lemma(&snapshot, builder.binding().clone()).unwrap();
        let nonempty = accept(
            &mut checker,
            builder.trusted_learned_clause(
                Box::new([Literal::positive(AtomRef::Term(TermRef::Original(terms.p)))]),
                ScopeId::FULL,
            ),
        );
        assert_eq!(checker.retained_raw_literals_for_test(), 0);
        let empty = accept(
            &mut checker,
            builder.trusted_learned_clause(Box::new([]), ScopeId::FULL),
        );
        let premise = match case {
            0 => empty,
            1 => nonempty,
            2 => {
                accept(
                    &mut checker,
                    builder.step(CertificateRule::Delete {
                        steps: Box::new([empty]),
                    }),
                );
                empty
            }
            _ => accept(
                &mut checker,
                builder.step(CertificateRule::OriginalRoot {
                    occurrence: InputOccurrence::Assertion(terms.p_assertion),
                    term: TermRef::Original(terms.p),
                }),
            ),
        };
        let outcome = checker.submit(builder.step(CertificateRule::FinalConflict {
            premise,
            requested: UnsatEvidenceLevel::Lemma,
        }));
        match case {
            0 => {
                assert!(matches!(outcome, CertificateOutcome::Accepted(_)));
                assert_eq!(checker.certified_level(), Some(UnsatEvidenceLevel::Lemma));
            }
            2 => assert_eq!(
                outcome,
                CertificateOutcome::Rejected(CertificateError::DeletedPremise)
            ),
            _ => assert_eq!(
                outcome,
                CertificateOutcome::Rejected(CertificateError::FinalConflictExpected)
            ),
        }
    }
}

#[test]
fn qf_uf_orbit_restriction_clause_names_every_locked_member_and_locks_each_it_names() {
    let mut session = Session::new();
    let sort = session.declare_sort("WideOrbitU").unwrap();
    let [a, b, c, d, x, y, z] = ["a", "b", "c", "d", "x", "y", "z"].map(|name| {
        let declaration = session.declare(name, &[], sort).unwrap();
        session.apply(declaration, &[]).unwrap()
    });
    let members = [a, b, c, d];
    let g = session.declare("g", &[sort], sort).unwrap();
    let images = members.map(|member| session.apply(g, &[member]).unwrap());
    let mut range = |candidate| {
        let leaves = members.map(|member| {
            session
                .construct(Operator::Equal, &[candidate, member])
                .unwrap()
        });
        let range = session.construct(Operator::Or, &leaves).unwrap();
        (leaves, range, session.assert(range, None).unwrap())
    };
    let ([xa, xb, xc, xd], x_range, x_assertion) = range(x);
    let ([ya, yb, yc, _], y_range, y_assertion) = range(y);
    // The range of every `(g member)` keeps the assertions invariant; `(g a)` is the candidate.
    let [([ga, gb, gc, _], g_range, g_assertion), ..] = images.map(&mut range);
    let outsider = session.construct(Operator::Equal, &[x, z]).unwrap();
    let not_outsider = session.construct(Operator::Not, &[outsider]).unwrap();
    let mention = session
        .construct(Operator::Or, &[outsider, not_outsider])
        .unwrap();
    session.assert(mention, None).unwrap();
    let apart = session.construct(Operator::Distinct, &[x, a]).unwrap();
    let not_apart = session.construct(Operator::Not, &[apart]).unwrap();
    let mention = session
        .construct(Operator::Or, &[apart, not_apart])
        .unwrap();
    session.assert(mention, None).unwrap();
    let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
    let candidates = [
        (x, x_assertion, x_range),
        (y, y_assertion, y_range),
        (images[0], g_assertion, g_range),
    ];
    // Submits the restrictions in turn, each as (candidate, fresh member, clause), and returns
    // the outcome of the last.
    let outcome = |restrictions: &[(usize, Term, &[Term])]| {
        let (mut builder, mut checker) = start(&snapshot, UnsatEvidenceLevel::Lemma);
        let premises = candidates.map(|(_, assertion, range)| {
            orbit_root(
                &mut builder,
                &mut checker,
                InputOccurrence::Assertion(assertion),
                range,
            )
        });
        let block = builder.begin_qf_uf_orbit_block_v1();
        let mut outcome = None;
        for (position, &(candidate, fresh, clause)) in restrictions.iter().enumerate() {
            assert!(matches!(
                outcome,
                None | Some(CertificateOutcome::Accepted(_))
            ));
            let step = builder.qf_uf_orbit_restriction_v1(
                block,
                position as u32,
                QfUfOrbitPermutationV1 {
                    members: members.map(TermRef::Original).into(),
                    transposition: [b, a, c, d].map(TermRef::Original).into(),
                    cycle: [d, a, b, c].map(TermRef::Original).into(),
                },
                premises[candidate],
                TermRef::Original(candidates[candidate].0),
                TermRef::Original(fresh),
                positive_clause(clause),
            );
            outcome = Some(checker.submit(step));
        }
        outcome.unwrap()
    };
    const X: usize = 0;
    const Y: usize = 1;
    const G: usize = 2;
    for (name, restrictions) in [
        ("the fresh member alone", &[(X, a, &[xa][..])][..]),
        ("a member beside the fresh one", &[(X, b, &[xa, xb])]),
        (
            "the next clause names what the first did",
            &[(X, b, &[xa, xb]), (Y, c, &[ya, yb, yc])],
        ),
        (
            "the member of the candidate and the fresh one",
            &[(G, b, &[ga, gb])],
        ),
        (
            "a member beside the candidate's and the fresh one",
            &[(G, b, &[ga, gb, gc])],
        ),
    ] {
        assert!(
            matches!(outcome(restrictions), CertificateOutcome::Accepted(_)),
            "{name}"
        );
    }
    for (name, restrictions) in [
        (
            "a term outside the orbit",
            &[(X, a, &[xa, outsider][..])][..],
        ),
        ("an equality of another candidate", &[(X, a, &[xa, yb])]),
        ("a disequality of the candidate", &[(X, a, &[apart])]),
        ("out of orbit order", &[(X, a, &[xb, xa])]),
        ("a member twice", &[(X, a, &[xa, xa])]),
        ("the fresh member left out", &[(X, c, &[xa, xb])]),
        ("every member", &[(X, a, &[xa, xb, xc, xd])]),
        (
            "more literals than members",
            &[(X, a, &[xa, xb, xc, xd, xd])],
        ),
        (
            "the member locked by the first clause left out",
            &[(X, a, &[xa]), (Y, b, &[yb])],
        ),
        (
            "the member locked by the first clause fresh again",
            &[(X, a, &[xa]), (Y, a, &[ya])],
        ),
        (
            "a member the first clause named beside its fresh one is fresh again",
            &[(X, b, &[xa, xb]), (Y, a, &[ya, yb])],
        ),
        (
            "a member the first clause named beside its fresh one is left out",
            &[(X, a, &[xa, xb]), (Y, c, &[ya, yc])],
        ),
        ("the member of the candidate left out", &[(G, b, &[gb])]),
        ("the member of the candidate is fresh", &[(G, a, &[ga])]),
    ] {
        assert_eq!(
            outcome(restrictions),
            CertificateOutcome::Rejected(CertificateError::InvalidSymmetryWitness),
            "{name}"
        );
    }
}

#[test]
fn qf_uf_orbit_restriction_folds_constants_without_a_checked_alias() {
    for (value, accepted) in [(false, true), (true, false)] {
        let mut session = Session::new();
        let sort = session.declare_sort("FoldOrbitU").unwrap();
        let [a, b, c, x] = ["a", "b", "c", "x"].map(|name| {
            let declaration = session.declare(name, &[], sort).unwrap();
            session.apply(declaration, &[]).unwrap()
        });
        let leaves =
            [a, b, c].map(|member| session.construct(Operator::Equal, &[x, member]).unwrap());
        let range = session.construct(Operator::Or, &leaves).unwrap();
        let range_assertion = session.assert(range, None).unwrap();
        let g = session
            .declare("g", &[session.bool_sort(), sort], sort)
            .unwrap();
        let truth = session.construct(Operator::BoolConst(true), &[]).unwrap();
        let not_true = session.construct(Operator::Not, &[truth]).unwrap();
        let constant = session.construct(Operator::BoolConst(value), &[]).unwrap();
        let left = session.apply(g, &[not_true, a]).unwrap();
        let right = session.apply(g, &[constant, a]).unwrap();
        // `(= (g (not true) a) (g false a))` holds in every interpretation; with `true` on the
        // right it constrains `a` alone.
        let fact = session.construct(Operator::Equal, &[left, right]).unwrap();
        session.assert(fact, None).unwrap();
        let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
        let (mut builder, mut checker) = start(&snapshot, UnsatEvidenceLevel::Lemma);
        let premise = orbit_root(
            &mut builder,
            &mut checker,
            InputOccurrence::Assertion(range_assertion),
            range,
        );
        let block = builder.begin_qf_uf_orbit_block_v1();
        let step = builder.qf_uf_orbit_restriction_v1(
            block,
            0,
            QfUfOrbitPermutationV1 {
                members: [a, b, c].map(TermRef::Original).into(),
                transposition: [b, a, c].map(TermRef::Original).into(),
                cycle: [c, a, b].map(TermRef::Original).into(),
            },
            premise,
            TermRef::Original(x),
            TermRef::Original(a),
            positive_clause(&[leaves[0]]),
        );
        let outcome = checker.submit(step);
        if accepted {
            assert!(
                matches!(outcome, CertificateOutcome::Accepted(_)),
                "{outcome:?}"
            );
        } else {
            assert_eq!(
                outcome,
                CertificateOutcome::Rejected(CertificateError::InvalidSymmetryWitness)
            );
        }
    }
}
