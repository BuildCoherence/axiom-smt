//! Equivalent bounded constructions preserve decisions and named branch evidence.

use super::*;
use crate::check_control::StopReason;
use crate::engine::nfa::{NfaBound, NfaInvalid, NfaOperation};
use crate::query::CheckLimits;

fn live() -> CheckControl {
    CheckControl::new(&CheckLimits::default())
}

fn system(assertions: &str) -> System {
    super::super::stab_reader::read_text(&format!("(set-logic QF_S)\n(declare-const x String)\n(declare-const y String)\n{assertions}\n(check-sat)\n")).unwrap()
}

fn bounded() -> NfaBudget {
    NfaBudget::new(200_000, 800_000, 10_000)
}

#[test]
fn a_completed_construction_keeps_its_decision() {
    assert_eq!(
        after_budget(Ok(7), || panic!(
            "a completed construction must be retained"
        ))
        .unwrap(),
        7
    );
}

#[test]
fn only_construction_bounds_select_an_alternative() {
    let first = NfaError::Incomplete {
        operation: NfaOperation::Build,
        bound: NfaBound::Work,
    };
    assert_eq!(after_budget(Err(first), || Ok(9)).unwrap(), 9);
    for error in [
        NfaError::Stopped(StopReason::Cancelled),
        NfaError::Invalid(NfaInvalid::SizeOverflow),
    ] {
        assert_eq!(
            after_budget::<u32>(Err(error), || panic!(
                "stops and invalid errors must propagate"
            ))
            .unwrap_err(),
            error
        );
    }
}

#[test]
fn alternative_exhaustion_remains_incomplete() {
    let first = NfaError::Incomplete {
        operation: NfaOperation::Build,
        bound: NfaBound::Work,
    };
    let second = NfaError::Incomplete {
        operation: NfaOperation::Build,
        bound: NfaBound::Edges,
    };
    assert_eq!(
        after_budget::<u32>(Err(first), || Err(second)).unwrap_err(),
        second
    );
}

#[test]
fn a_prefix_and_contains_language_preserve_the_direct_nfa_decision() {
    let input = system(
        r#"(assert (= x (str.++ "\u{5c}\u{74}" y)))
(assert (str.in_re x (re.++ (re.* re.allchar) (str.to_re "\u{5c}\u{3c}SCRIPT") (re.* re.allchar))))"#,
    );
    let reduced =
        super::super::stab_pre::preprocess(&input, NfaBudget::unbounded(), &live()).unwrap();
    let nodes = super::super::stab_graph::inclusion_nodes(&reduced.system);
    let order = super::super::stab_graph::topo_order(&reduced.system, &nodes, &live())
        .unwrap()
        .unwrap();
    assert!(
        branch_search_using(&reduced.system, &nodes, &order, bounded(), &live(), false)
            .unwrap()
            .0
            .is_some()
    );
    let answer = super::super::stab::decide_system(&input, bounded(), &live()).unwrap();
    assert!(matches!(answer, super::super::stab::Answer::Sat { .. }));
}

#[test]
fn reachable_memberships_follow_a_full_product_bound() {
    let text = "a".repeat(100);
    let input = system(&format!("(assert (str.in_re x (str.to_re \"{text}\")))\n(assert (str.in_re x (str.to_re \"{text}\")))"));
    let answer =
        super::super::stab::decide_system(&input, NfaBudget::new(200, 2000, 5000), &live())
            .unwrap();
    assert!(matches!(answer, super::super::stab::Answer::Sat { .. }));
}

#[test]
fn empty_refined_noodles_record_their_closures() {
    let input = system("(assert (= (str.++ x x) \"ab\"))");
    let answer = super::super::stab::decide_system(&input, bounded(), &live()).unwrap();
    assert!(matches!(
        answer,
        super::super::stab::Answer::Incomplete(
            super::super::stab::IncompleteReason::UncheckedClosure(
                super::super::stab::ClosureKind::EmptyNoodleVariable
            )
        )
    ));
    let answer = super::super::stab::search_system(&input, bounded(), &live()).unwrap();
    let super::super::stab::Answer::Unsat {
        dead_branches,
        branch_tree,
        closures,
        ..
    } = answer
    else {
        panic!("expected closed refined branches, got {answer:?}");
    };
    assert_eq!(dead_branches, 3);
    assert_eq!(branch_tree, 3);
    assert_eq!(
        closures,
        (0..3)
            .map(|noodle| BranchClosure::EmptyNoodleVariable {
                assertion: 0,
                direction: 0,
                noodle,
                variable: 0
            })
            .collect::<Vec<_>>()
    );
}

#[test]
fn reachable_inclusion_follows_a_full_difference_bound() {
    let left = "a".repeat(100);
    let right = "a".repeat(99);
    let input = system(&format!("(assert (= x (str.++ y \"a\")))\n(assert (str.in_re x (str.to_re \"{left}\")))\n(assert (str.in_re y (str.to_re \"{right}\")))"));
    let budget = NfaBudget::new(20_000, 20_000, 5_000);
    let reduced =
        super::super::stab_pre::preprocess(&input, NfaBudget::unbounded(), &live()).unwrap();
    assert!(super::super::stab_graph::is_chain_free(&reduced.system, &live()).unwrap());
    let nodes = super::super::stab_graph::inclusion_nodes(&reduced.system);
    let order = super::super::stab_graph::topo_order(&reduced.system, &nodes, &live())
        .unwrap()
        .unwrap();
    assert!(matches!(
        branch_search_using(&reduced.system, &nodes, &order, budget, &live(), false),
        Err(NfaError::Incomplete { .. })
    ));
    let answer = super::super::stab::decide_system(&input, budget, &live()).unwrap();
    assert!(matches!(answer, super::super::stab::Answer::Sat { .. }));
}

#[test]
fn symbolic_memberships_match_original_relations_on_finite_words() {
    use super::super::stab::Membership;
    use super::super::RegExpr;
    let point = |n| crate::regular_language::CodePoint::new(n).unwrap();
    let atoms = vec![
        RegExpr::None,
        RegExpr::All,
        RegExpr::AllChar,
        RegExpr::ToRe { word: vec![] },
        RegExpr::ToRe {
            word: vec![point(97)],
        },
        RegExpr::ToRe {
            word: vec![point(97), point(98)],
        },
        RegExpr::Range {
            lo: point(97),
            hi: point(98),
        },
        RegExpr::Range {
            lo: point(98),
            hi: point(97),
        },
    ];
    let mut expressions = atoms.clone();
    for (i, a) in atoms.iter().enumerate() {
        let b = &atoms[(i + 3) % atoms.len()];
        let n = u32::try_from(i % 3).unwrap();
        expressions.extend([
            RegExpr::Comp(Box::new(a.clone())),
            RegExpr::Star(Box::new(a.clone())),
            RegExpr::Plus(Box::new(a.clone())),
            RegExpr::Opt(Box::new(a.clone())),
            RegExpr::Pow {
                base: Box::new(a.clone()),
                exponent: n,
            },
            RegExpr::Loop {
                base: Box::new(a.clone()),
                lower: n,
                upper: 2,
            },
            RegExpr::Union {
                e0: Box::new(a.clone()),
                e1: Box::new(b.clone()),
            },
            RegExpr::Inter {
                e0: Box::new(a.clone()),
                e1: Box::new(b.clone()),
            },
            RegExpr::Diff {
                e0: Box::new(a.clone()),
                e1: Box::new(b.clone()),
            },
            RegExpr::Concat {
                e0: Box::new(a.clone()),
                e1: Box::new(b.clone()),
            },
            RegExpr::Concat {
                e0: Box::new(RegExpr::Comp(Box::new(a.clone()))),
                e1: Box::new(RegExpr::Star(Box::new(b.clone()))),
            },
            RegExpr::Star(Box::new(RegExpr::Comp(Box::new(RegExpr::Union {
                e0: Box::new(a.clone()),
                e1: Box::new(b.clone()),
            })))),
        ]);
    }
    let mut words = vec![vec![]];
    for length in 1..=3 {
        for bits in 0..(1 << length) {
            words.push((0..length).map(|j| point(97 + ((bits >> j) & 1))).collect());
        }
    }
    let budget = NfaBudget::unbounded();
    for expr in &expressions {
        for word in &words {
            let expected =
                super::super::stab_validate::membership(expr, word, budget, &live()).unwrap();
            for positive in [false, true] {
                let input = System {
                    nvars: 1,
                    equations: vec![],
                    memberships: vec![
                        Membership {
                            idx: 0,
                            var: 0,
                            positive,
                            expr: expr.clone(),
                        },
                        Membership {
                            idx: 1,
                            var: 0,
                            positive: true,
                            expr: RegExpr::ToRe { word: word.clone() },
                        },
                    ],
                };
                let answer =
                    super::super::stab_lazy::membership_word(&input, 0, budget, &live()).unwrap();
                assert_eq!(
                    answer.is_some(),
                    expected == positive,
                    "{expr:?}, {word:?}, {positive}"
                );
                if let Some(found) = answer {
                    assert_eq!(&found, word);
                }
            }
        }
    }
    assert_eq!((expressions.len(), words.len()), (104, 15));
}

#[test]
fn pinned_complements_use_original_membership_contradictions() {
    let rejected = system(
        r#"(assert (= x "a"))
(assert (str.in_re x (re.comp (str.to_re "a"))))"#,
    );
    let answer = super::super::stab::decide_system(&rejected, bounded(), &live()).unwrap();
    assert!(matches!(
        answer,
        super::super::stab::Answer::Incomplete(
            super::super::stab::IncompleteReason::UncheckedClosure(
                super::super::stab::ClosureKind::PinMembership
            )
        )
    ));
    let answer = super::super::stab::search_system(&rejected, bounded(), &live()).unwrap();
    assert!(
        matches!(answer, super::super::stab::Answer::Unsat { closures, .. } if closures == vec![BranchClosure::PinMembership { assertions: vec![1] }])
    );
    let accepted = system(
        r#"(assert (= x "b"))
(assert (str.in_re x (re.comp (str.to_re "a"))))"#,
    );
    assert!(matches!(
        super::super::stab::decide_system(&accepted, bounded(), &live()).unwrap(),
        super::super::stab::Answer::Sat { .. }
    ));
}
