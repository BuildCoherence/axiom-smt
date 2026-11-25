use super::*;
use crate::engine::encode::structural_capture::{CapturedOrbit, CapturedTheory};

fn support_fixture() -> (QuerySnapshot, CheckControl, CapturedTerm, CapturedTerm) {
    use crate::command::{execute, CommandOutcomeKind, CommandRequest};
    use crate::query::CheckLimits;
    use crate::reader::{ReadOutcome, SExprReader};
    let (mut session, first, _) = crate::engine::encode::tests::prepared_script(
        "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(assert p)(push 1)(assert (or p q))(check-sat)",
    );
    let current = CapturedTerm::Original(first.ir_id(first.assertions()[0].term).unwrap());
    let absent = CapturedTerm::Original(first.ir_id(first.assertions()[1].term).unwrap());
    let mut reader = SExprReader::new("support.smt2");
    reader.feed(b"(pop 1)(check-sat)").unwrap();
    reader.finish();
    while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
        let outcome = execute(&mut session, form, CheckLimits::default()).unwrap();
        if let CommandOutcomeKind::Request(CommandRequest::Check(prepared)) = outcome.kind {
            let (snapshot, control) = prepared.into_ready().unwrap();
            return (snapshot, control, current, absent);
        }
    }
    panic!("missing later check");
}

fn support_capture(
    snapshot: &QuerySnapshot,
    current: CapturedTerm,
    absent: CapturedTerm,
) -> StructuralCapture {
    let mut capture = StructuralCapture::default();
    for recipe in [
        IntroductionRecipe::Term {
            sort: snapshot.bool_sort(),
            operator: Operator::BoolConst(true),
            arguments: Box::new([]),
        },
        IntroductionRecipe::Atom {
            variable: Var(0),
            term: CapturedTerm::Derived(0),
        },
        IntroductionRecipe::Atom {
            variable: Var(1),
            term: current,
        },
        IntroductionRecipe::Atom {
            variable: Var(2),
            term: absent,
        },
        IntroductionRecipe::Scope {
            support: Box::new([]),
            assumptions: Box::new([]),
        },
        IntroductionRecipe::Term {
            sort: snapshot.bool_sort(),
            operator: Operator::BoolConst(false),
            arguments: Box::new([]),
        },
        IntroductionRecipe::Atom {
            variable: Var(3),
            term: CapturedTerm::Derived(5),
        },
    ] {
        capture.push_introduction_for_test(recipe);
    }
    capture
}

fn support_state<'a>(
    capture: &'a StructuralCapture,
    snapshot: &'a QuerySnapshot,
    control: &'a CheckControl,
) -> SemanticRetirement<'a> {
    SemanticRetirement {
        closure: NeededRecords::new(capture, snapshot, control).unwrap(),
        obsolete: vec![false, false, false, true, false, false, false],
        variables: FxHashSet::from_iter([Var(2), Var(3)]),
    }
}

#[test]
fn semantic_retirement_purge_support_keys_require_earlier_providers() {
    let (snapshot, control, current, absent) = support_fixture();
    let mut capture = support_capture(&snapshot, current, absent);
    let state = support_state(&capture, &snapshot, &control);
    assert!(!state.term(current, 7).unwrap());
    assert!(state.term(absent, 7).unwrap());
    assert!(!state.term(CapturedTerm::Derived(0), 7).unwrap());
    assert!(matches!(
        state.term(CapturedTerm::Derived(0), 0),
        Err(RetainedPreparationError::Rejected(
            ReuseRejection::CheckedReplay(ReplayIncompatibility::CyclicRecipe)
        ))
    ));
    assert!(matches!(
        state.term(CapturedTerm::Derived(1), 7),
        Err(RetainedPreparationError::Rejected(
            ReuseRejection::CheckedReplay(ReplayIncompatibility::MissingRecipe)
        ))
    ));
    assert!(!state.variable(Var(1), 7).unwrap());
    assert!(state.variable(Var(2), 7).unwrap());
    assert!(state.variable(Var(3), 7).unwrap());
    capture.push_introduction_for_test(IntroductionRecipe::Atom {
        variable: Var(1),
        term: current,
    });
    let state = support_state(&capture, &snapshot, &control);
    assert!(matches!(
        state.variable(Var(1), 7),
        Err(RetainedPreparationError::Rejected(
            ReuseRejection::CheckedReplay(ReplayIncompatibility::CyclicRecipe)
        ))
    ));
}

#[test]
fn semantic_retirement_purge_literals_preserve_sign_and_provider_support() {
    let (snapshot, control, current, absent) = support_fixture();
    let capture = support_capture(&snapshot, current, absent);
    let mut state = support_state(&capture, &snapshot, &control);
    for positive in [false, true] {
        for (atom, expected) in [
            (CapturedAtom::SatVariable(Var(1)), false),
            (CapturedAtom::SatVariable(Var(2)), true),
            (CapturedAtom::Term(current), false),
            (CapturedAtom::Term(absent), true),
        ] {
            assert_eq!(
                state
                    .literal(&CapturedLiteral { atom, positive }, 7)
                    .unwrap(),
                expected
            );
        }
        state.obsolete[2] = true;
        assert!(state
            .literal(
                &CapturedLiteral {
                    atom: CapturedAtom::Term(current),
                    positive
                },
                7
            )
            .unwrap());
        state.obsolete[2] = false;
        state.obsolete[3] = false;
        assert!(state
            .literal(
                &CapturedLiteral {
                    atom: CapturedAtom::Term(absent),
                    positive
                },
                7
            )
            .unwrap());
        state.obsolete[3] = true;
    }
}

#[test]
fn semantic_retirement_purge_theory_nodes_require_each_term_and_keep_constants() {
    let (snapshot, control, current, absent) = support_fixture();
    let capture = support_capture(&snapshot, current, absent);
    let state = support_state(&capture, &snapshot, &control);
    for boolean in [false, true] {
        assert!(!state.node(CapturedUfNode::Bool(boolean), 7).unwrap());
        assert!(!state
            .node(
                CapturedUfNode::Equality([
                    CapturedUfTerm::Bool(boolean),
                    CapturedUfTerm::Term(current)
                ]),
                7
            )
            .unwrap());
    }
    for terms in [[current, current], [current, absent], [absent, current]] {
        assert_eq!(
            state
                .node(CapturedUfNode::Equality(terms.map(CapturedUfTerm::Term)), 7)
                .unwrap(),
            terms.contains(&absent)
        );
    }
}

#[test]
fn semantic_retirement_purge_recipe_support_tracks_each_semantic_operand() {
    let (snapshot, control, current, absent) = support_fixture();
    let current_node = CapturedUfNode::Term(current);
    let absent_node = CapturedUfNode::Term(absent);
    let lit = |variable| CapturedLiteral {
        atom: CapturedAtom::SatVariable(variable),
        positive: true,
    };
    let mut cases = Vec::new();
    for missing in [false, true] {
        let term = if missing { absent } else { current };
        let variable = if missing { Var(2) } else { Var(1) };
        let premise = if missing { 3 } else { 2 };
        let node = if missing { absent_node } else { current_node };
        cases.extend([
            (
                IntroductionRecipe::Rewrite {
                    rule: RewriteRuleId::DOUBLE_NEGATION,
                    from: term,
                    to: current,
                    premises: Box::new([]),
                    scope: 4,
                },
                missing,
            ),
            (
                IntroductionRecipe::Rewrite {
                    rule: RewriteRuleId::DOUBLE_NEGATION,
                    from: current,
                    to: term,
                    premises: Box::new([]),
                    scope: 4,
                },
                missing,
            ),
            (
                IntroductionRecipe::Rewrite {
                    rule: RewriteRuleId::DOUBLE_NEGATION,
                    from: current,
                    to: current,
                    premises: Box::new([premise]),
                    scope: 4,
                },
                missing,
            ),
            (
                IntroductionRecipe::Definition {
                    variable: Var(0),
                    term: current,
                    direction: DefinitionDirection::Both,
                    auxiliaries: Box::new([(Var(3), term)]),
                    clauses: Box::new([]),
                    scope: 4,
                },
                missing,
            ),
            (
                IntroductionRecipe::DefaultEncoding {
                    literal: Var(0).pos(),
                    term: current,
                    direction: DefinitionDirection::Both,
                    auxiliaries: Box::new([(Var(3), term)]),
                    clauses: Box::new([]),
                    scope: 4,
                },
                missing,
            ),
            (
                IntroductionRecipe::Proxy {
                    variable: Var(0),
                    term: current,
                    source: variable.pos(),
                    clauses: Box::new([]),
                    scope: 4,
                },
                missing,
            ),
            (
                IntroductionRecipe::Alias {
                    term,
                    literal: Var(1).pos(),
                },
                missing,
            ),
            (
                IntroductionRecipe::Alias {
                    term: current,
                    literal: variable.pos(),
                },
                missing,
            ),
            (
                IntroductionRecipe::ImpliedEquality {
                    source: InputOccurrence::Assertion(snapshot.assertions()[0].id),
                    clause: Box::new([variable.pos()]),
                    scope: 4,
                },
                missing,
            ),
            (
                IntroductionRecipe::EqualityAtom {
                    variable: Var(0),
                    left: term,
                    right: current,
                },
                missing,
            ),
            (
                IntroductionRecipe::EqualityAtom {
                    variable: Var(0),
                    left: current,
                    right: term,
                },
                missing,
            ),
            (
                IntroductionRecipe::TrustedLearned {
                    clause: Box::new([lit(variable)]),
                    scope: None,
                },
                missing,
            ),
        ]);
        for theory in [
            CapturedTheory {
                clause: Box::new([lit(variable)]),
                literals: Box::new([]),
                steps: Box::new([]),
                scope: None,
            },
            CapturedTheory {
                clause: Box::new([]),
                literals: Box::new([node]),
                steps: Box::new([]),
                scope: None,
            },
            CapturedTheory {
                clause: Box::new([]),
                literals: Box::new([]),
                steps: Box::new([CapturedUfStep::Congruence {
                    left: node,
                    right: current_node,
                    swapped: false,
                }]),
                scope: None,
            },
            CapturedTheory {
                clause: Box::new([]),
                literals: Box::new([]),
                steps: Box::new([CapturedUfStep::Congruence {
                    left: current_node,
                    right: node,
                    swapped: true,
                }]),
                scope: None,
            },
            CapturedTheory {
                clause: Box::new([]),
                literals: Box::new([]),
                steps: Box::new([CapturedUfStep::EqualityTrue { node }]),
                scope: None,
            },
            CapturedTheory {
                clause: Box::new([]),
                literals: Box::new([]),
                steps: Box::new([CapturedUfStep::EqualityFalse { node }]),
                scope: None,
            },
            CapturedTheory {
                clause: Box::new([]),
                literals: Box::new([]),
                steps: Box::new([CapturedUfStep::EqualityArguments { node }]),
                scope: None,
            },
        ] {
            cases.push((IntroductionRecipe::Theory(Box::new(theory)), missing));
        }
        for slot in 0..7 {
            let mut orbit = CapturedOrbit {
                rule: crate::certify::OrbitRuleId::QF_UF_ORBIT_RESTRICTION_V1,
                block: 0,
                position: 0,
                members: Box::new([current]),
                transposition: Box::new([current]),
                cycle: Box::new([current]),
                range_premise: 2,
                candidate: current,
                fresh: current,
                clause: Box::new([lit(Var(1))]),
            };
            match slot {
                0 => orbit.members[0] = term,
                1 => orbit.transposition[0] = term,
                2 => orbit.cycle[0] = term,
                3 => orbit.candidate = term,
                4 => orbit.fresh = term,
                5 => orbit.range_premise = premise,
                _ => orbit.clause[0] = lit(variable),
            }
            cases.push((IntroductionRecipe::Orbit(Box::new(orbit)), missing));
        }
    }
    for (recipe, expected) in cases {
        let label = format!("{recipe:?}");
        let mut capture = support_capture(&snapshot, current, absent);
        capture.push_introduction_for_test(recipe);
        let state = support_state(&capture, &snapshot, &control);
        assert_eq!(state.record(7).unwrap(), expected, "{label}");
    }
}

#[test]
fn semantic_retirement_purge_scope_validation_covers_each_retirable_kind() {
    let (snapshot, control, current, absent) = support_fixture();
    for recipe in [
        IntroductionRecipe::Definition {
            variable: Var(0),
            term: current,
            direction: DefinitionDirection::Both,
            auxiliaries: Box::new([]),
            clauses: Box::new([]),
            scope: 4,
        },
        IntroductionRecipe::DefaultEncoding {
            literal: Var(0).pos(),
            term: current,
            direction: DefinitionDirection::Both,
            auxiliaries: Box::new([]),
            clauses: Box::new([]),
            scope: 4,
        },
        IntroductionRecipe::Proxy {
            variable: Var(0),
            term: current,
            source: Var(1).pos(),
            clauses: Box::new([]),
            scope: 4,
        },
        IntroductionRecipe::TermIte {
            term: current,
            clauses: Box::new([]),
            scope: 4,
        },
        IntroductionRecipe::Theory(Box::new(CapturedTheory {
            clause: Box::new([]),
            literals: Box::new([]),
            steps: Box::new([]),
            scope: Some(4),
        })),
        IntroductionRecipe::TrustedLearned {
            clause: Box::new([]),
            scope: Some(4),
        },
    ] {
        let mut capture = support_capture(&snapshot, current, absent);
        capture.push_introduction_for_test(recipe);
        let mut state = support_state(&capture, &snapshot, &control);
        state.validate_scope(7).unwrap();
        while let Some(index) = state.closure.pending.pop() {
            state.closure.dependencies(index).unwrap();
        }
    }
    let mut capture = support_capture(&snapshot, current, absent);
    capture.push_introduction_for_test(IntroductionRecipe::Root {
        occurrence: InputOccurrence::Assertion(snapshot.assertions()[0].id),
        clauses: Box::new([]),
        lowered: false,
    });
    let mut state = support_state(&capture, &snapshot, &control);
    assert!(matches!(
        state.validate_scope(7),
        Err(RetainedPreparationError::Rejected(
            ReuseRejection::CheckedReplay(ReplayIncompatibility::MissingRecipe)
        ))
    ));
}
