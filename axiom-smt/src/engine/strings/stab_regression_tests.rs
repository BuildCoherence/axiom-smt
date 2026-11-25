use super::stab::{decide_system, Answer, IncompleteReason, System};
use super::stab_tests::{
    budget, eq, incomplete, lit, live, mem, sat, star, stop_at, stopped, var, word,
};
use super::RegExpr;
use crate::check_control::CheckControl;
use crate::engine::nfa::operations::membership;
use crate::query::{CancellationToken, CheckLimits};

#[test]
fn literal_chain_membership_keeps_the_variable_cycle() {
    let system = System {
        nvars: 3,
        equations: vec![
            eq(0, vec![var(1)], vec![lit(&[97, 97]), var(0)]),
            eq(1, vec![var(2)], vec![var(1), lit(&[97])]),
        ],
        memberships: vec![mem(2, 2, contains(98), true)],
    };
    let _ = sat(&system, &live());
}

#[test]
fn product_slice_keeps_a_variable_self_loop() {
    let aut = vec![crate::regular_language::Nfa::universal().nfa().clone(); 2];
    let refined = super::stab_product::refine(&[var(0)], &[var(1)], &aut, budget(), &live())
        .expect("the product fits");
    assert!(
        refined
            .auts
            .iter()
            .any(|a| membership(&a[0], &word(&[97]), &budget(), &live(),)
                .expect("the word check fits")),
        "a valid variable word was dropped"
    );
}

#[test]
fn smaller_literal_systems_keep_their_witnesses() {
    for equations in [
        vec![eq(0, vec![var(1)], vec![lit(&[97]), var(0)])],
        vec![eq(0, vec![var(1)], vec![var(0), lit(&[99])])],
        vec![eq(0, vec![var(1)], vec![lit(&[97]), var(0), lit(&[99])])],
    ] {
        let system = System {
            nvars: 2,
            equations,
            memberships: vec![mem(2, 1, contains(98), true)],
        };
        let _ = sat(&system, &live());
    }
}

fn contains(c: u32) -> RegExpr {
    RegExpr::Concat {
        e0: Box::new(RegExpr::Star(Box::new(RegExpr::AllChar))),
        e1: Box::new(RegExpr::Concat {
            e0: Box::new(RegExpr::ToRe { word: word(&[c]) }),
            e1: Box::new(RegExpr::Star(Box::new(RegExpr::AllChar))),
        }),
    }
}

#[test]
fn original_literal_membership_shape_has_a_checked_model() {
    let system = super::stab_reader::read_text(
        r#"
(set-logic QF_S)
(declare-const v String)
(declare-const prefix String)
(declare-const x String)
(declare-const suffix String)
(declare-const y String)
(assert (= prefix "last_seen_users_panel/locale/"))
(assert (= x (str.++ prefix v)))
(assert (= suffix ".php"))
(assert (= y (str.++ x suffix)))
(assert (str.in_re y (re.++ (re.* re.allchar) (str.to_re "/evil") (re.* re.allchar))))
(check-sat)
"#,
    )
    .unwrap();
    let _ = sat(&system, &live());
}

#[test]
fn segment_keeps_a_two_state_cycle() {
    let mut builder = super::Builder::new(budget());
    let expression = RegExpr::Star(Box::new(RegExpr::ToRe {
        word: word(&[97, 98]),
    }));
    let cycle = builder.build(&expression, &live()).unwrap().nfa().clone();
    let aut = vec![
        cycle,
        crate::regular_language::Nfa::universal().nfa().clone(),
    ];
    let refined =
        super::stab_product::refine(&[var(0)], &[var(1)], &aut, budget(), &live()).unwrap();
    for w in [word(&[]), word(&[97, 98]), word(&[97, 98, 97, 98])] {
        assert!(refined
            .auts
            .iter()
            .any(|a| membership(&a[0], &w, &budget(), &live()).unwrap()));
    }
}

#[test]
fn segment_keeps_all_interval_letters() {
    let aut = vec![crate::regular_language::Nfa::universal().nfa().clone(); 2];
    let refined =
        super::stab_product::refine(&[var(0)], &[var(1)], &aut, budget(), &live()).unwrap();
    for w in [word(&[0]), word(&[97]), word(&[200]), word(&[0x2ffff])] {
        assert!(refined
            .auts
            .iter()
            .any(|a| membership(&a[0], &w, &budget(), &live()).unwrap()));
    }
}

#[test]
fn every_literal_split_has_a_surviving_boundary_tuple() {
    let aut = vec![crate::regular_language::Nfa::universal().nfa().clone(); 2];
    let refined = super::stab_product::refine(
        &[var(0), var(1)],
        &[lit(&[97, 98])],
        &aut,
        budget(),
        &live(),
    )
    .unwrap();
    for (x, y) in [
        (word(&[]), word(&[97, 98])),
        (word(&[97]), word(&[98])),
        (word(&[97, 98]), word(&[])),
    ] {
        assert!(refined
            .auts
            .iter()
            .any(|a| membership(&a[0], &x, &budget(), &live()).unwrap()
                && membership(&a[1], &y, &budget(), &live()).unwrap()));
    }
}

#[test]
fn negative_membership_survives_literal_refinement() {
    let system = System {
        nvars: 2,
        equations: vec![eq(
            0,
            vec![var(1)],
            vec![lit(&[97, 97]), var(0), lit(&[97])],
        )],
        memberships: vec![mem(1, 1, contains(98), false)],
    };
    let _ = sat(&system, &live());
}

#[test]
fn repeated_variable_under_membership_keeps_the_common_word() {
    let system = System {
        nvars: 2,
        equations: vec![eq(
            0,
            vec![var(1)],
            vec![lit(&[97]), var(0), var(0), lit(&[97])],
        )],
        memberships: vec![mem(1, 1, contains(98), true)],
    };
    let _ = sat(&system, &live());
}

#[test]
fn a_failed_original_recheck_is_typed_incomplete() {
    let system = System {
        nvars: 0,
        equations: vec![eq(0, vec![lit(&[97])], vec![lit(&[98])])],
        memberships: vec![],
    };
    assert_eq!(
        incomplete(&system, &live()),
        IncompleteReason::WitnessRecheck
    );
}

#[test]
fn an_empty_membership_has_a_named_closure() {
    let system = System {
        nvars: 1,
        equations: vec![],
        memberships: vec![mem(0, 0, RegExpr::None, true)],
    };
    let answer = decide_system(&system, budget(), &live()).unwrap();
    assert!(matches!(answer, Answer::Unsat { closures, .. }
        if closures == vec![super::stab::BranchClosure::EmptyVariable { variable: 0 }]));
}

#[test]
fn a_cancelled_pin_contradiction_is_stopped() {
    let token = CancellationToken::new();
    token.cancel();
    let control = CheckControl::new(&CheckLimits {
        cancellation: Some(token),
        ..CheckLimits::default()
    });
    let system = System {
        nvars: 1,
        equations: vec![eq(0, vec![var(0)], vec![lit(&[97])])],
        memberships: vec![mem(0, 0, star(98), true)],
    };
    stopped(&system, &control);
}

#[test]
fn a_stop_after_preprocessing_is_stopped() {
    let system = System {
        nvars: 1,
        equations: vec![eq(0, vec![var(0)], vec![lit(&[97])])],
        memberships: vec![],
    };
    stopped(&system, &stop_at(2));
}

#[test]
fn a_stop_after_original_recheck_is_stopped() {
    let system = System {
        nvars: 1,
        equations: vec![eq(0, vec![var(0)], vec![lit(&[97])])],
        memberships: vec![],
    };
    stopped(&system, &stop_at(3));
}

#[test]
fn slice_intersections_obey_the_caller_budget() {
    use crate::engine::nfa::{NfaBound, NfaBudget, NfaError};
    use crate::regular_language::Nfa;
    let aut = vec![
        Nfa::literal(&word(&[97])).nfa().clone(),
        Nfa::universal().nfa().clone(),
    ];
    let small = NfaBudget::new(3, 100, 1_000_000);
    let answer = super::stab_product::refine(&[var(0)], &[var(1)], &aut, small, &live());
    assert!(matches!(
        answer,
        Err(NfaError::Incomplete {
            bound: NfaBound::States,
            ..
        })
    ));
}

#[test]
fn empty_left_side_preserves_a_nullable_solution() {
    use crate::regular_language::Nfa;
    let aut = vec![Nfa::universal().nfa().clone()];
    let refined = super::stab_product::refine(&[], &[var(0)], &aut, budget(), &live()).unwrap();
    assert!(!refined.auts.is_empty());
    assert!(refined
        .auts
        .iter()
        .any(|a| membership(&a[0], &word(&[97]), &budget(), &live()).unwrap()));
}

#[test]
fn empty_left_side_has_no_nonnullable_noodle() {
    use crate::regular_language::Nfa;
    let aut = vec![Nfa::universal().nfa().clone()];
    let refined = super::stab_product::refine(&[], &[lit(&[97])], &aut, budget(), &live()).unwrap();
    assert!(refined.auts.is_empty());
    assert_eq!(refined.noodles, 0);
}

#[test]
fn refining_one_side_invalidates_the_other_sides_same_occurrence() {
    let system = System {
        nvars: 2,
        equations: vec![eq(0, vec![var(0)], vec![lit(&[64]), var(1)])],
        memberships: vec![mem(
            1,
            1,
            RegExpr::Union {
                e0: Box::new(RegExpr::ToRe { word: word(&[98]) }),
                e1: Box::new(RegExpr::ToRe { word: word(&[97]) }),
            },
            true,
        )],
    };
    let _ = sat(&system, &live());
}

mod lazy_memberships {
    use crate::check_control::CheckControl;
    use crate::engine::nfa::{NfaBudget, NfaBuilder};
    use crate::engine::strings::stab::System;
    use crate::engine::strings::stab_lazy::{difference_word, membership_word};
    use crate::regular_language::{CodePoint, Nfa, NfaSource};
    fn live() -> CheckControl {
        CheckControl::new(&crate::query::CheckLimits::default())
    }
    fn word(text: &str) -> Vec<CodePoint> {
        text.chars()
            .map(|c| CodePoint::new(u32::from(c)).unwrap())
            .collect()
    }
    fn system(assertions: &str) -> System {
        crate::engine::strings::stab_reader::read_text(&format!(
            "(set-logic QF_S)
(declare-const x String)
{assertions}
(check-sat)
"
        ))
        .unwrap()
    }

    fn suffix_family(k: u32) -> (super::super::RegExpr, super::super::RegExpr) {
        use super::super::RegExpr;
        let a = RegExpr::Concat {
            e0: Box::new(RegExpr::ToRe { word: word("a") }),
            e1: Box::new(RegExpr::Pow {
                exponent: k,
                base: Box::new(RegExpr::AllChar),
            }),
        };
        let b = RegExpr::Concat {
            e0: Box::new(RegExpr::Star(Box::new(RegExpr::AllChar))),
            e1: Box::new(a.clone()),
        };
        (a, b)
    }

    fn memberships(exprs: Vec<(super::super::RegExpr, bool)>) -> System {
        System {
            nvars: 1,
            equations: vec![],
            memberships: exprs
                .into_iter()
                .enumerate()
                .map(|(i, (expr, positive))| super::super::stab::Membership {
                    idx: u32::try_from(i).unwrap(),
                    var: 0,
                    expr,
                    positive,
                })
                .collect(),
        }
    }

    #[test]
    fn exponential_suffix_negative_membership_fits_ten_thousand_steps() {
        for k in [12, 24, 48] {
            let (a, b) = suffix_family(k);
            let input = memberships(vec![(a, true), (b, false)]);
            assert_eq!(
                membership_word(&input, 0, NfaBudget::new(200_000, 800_000, 10_000), &live())
                    .unwrap(),
                None
            );
        }
    }

    #[test]
    fn exponential_suffix_complement_fits_ten_thousand_steps() {
        for k in [12, 24, 48] {
            let (a, b) = suffix_family(k);
            let input = memberships(vec![
                (a, true),
                (super::super::RegExpr::Comp(Box::new(b)), true),
            ]);
            assert_eq!(
                membership_word(&input, 0, NfaBudget::new(200_000, 800_000, 10_000), &live())
                    .unwrap(),
                None
            );
        }
    }

    #[test]
    fn exponential_suffix_difference_fits_ten_thousand_steps() {
        for k in [12, 24, 48] {
            let (a, b) = suffix_family(k);
            let input = memberships(vec![(
                super::super::RegExpr::Diff {
                    e0: Box::new(a),
                    e1: Box::new(b),
                },
                true,
            )]);
            assert_eq!(
                membership_word(&input, 0, NfaBudget::new(200_000, 800_000, 10_000), &live())
                    .unwrap(),
                None
            );
        }
    }

    #[test]
    fn exponential_suffix_inclusion_fits_ten_thousand_steps() {
        for k in [12, 24, 48] {
            let (a, b) = suffix_family(k);
            let mut builder = super::super::Builder::new(NfaBudget::unbounded());
            let a = builder.build(&a, &live()).unwrap();
            let b = builder.build(&b, &live()).unwrap();
            assert_eq!(
                difference_word(
                    a.nfa(),
                    b.nfa(),
                    NfaBudget::new(200_000, 800_000, 10_000),
                    &live()
                )
                .unwrap(),
                None
            );
        }
    }

    #[test]
    fn a_large_loop_does_not_expand_before_an_empty_witness() {
        let input = memberships(vec![(
            super::super::RegExpr::Loop {
                lower: 0,
                upper: u32::MAX,
                base: Box::new(super::super::RegExpr::AllChar),
            },
            true,
        )]);
        assert!(
            matches!(super::super::stab::decide_system(&input, NfaBudget::new(100, 100, 500), &live()).unwrap(), super::super::stab::Answer::Sat { witness } if witness == vec![(0, vec![])])
        );
    }

    #[test]
    fn subset_subsumption_preserves_a_nonempty_inclusion_difference() {
        let mut builder = NfaBuilder::unbounded(NfaSource::Mathematical);
        let dead = builder.add_state().unwrap();
        let empty = builder.add_state().unwrap();
        builder.set_start(dead).unwrap();
        builder.set_start(empty).unwrap();
        builder.set_accepting(empty).unwrap();
        builder
            .add_labelled(
                dead,
                0,
                crate::regular_language::MAX_STRING_CODE_POINT,
                dead,
            )
            .unwrap();
        let b = builder.freeze().unwrap();
        assert_eq!(
            difference_word(Nfa::universal().nfa(), &b, NfaBudget::unbounded(), &live()).unwrap(),
            Some(vec![CodePoint::new(0).unwrap()])
        );
    }

    #[test]
    fn local_minterms_reach_the_alphabet_endpoint() {
        let max = crate::regular_language::MAX_STRING_CODE_POINT;
        let input = memberships(vec![
            (super::super::RegExpr::AllChar, true),
            (
                super::super::RegExpr::Range {
                    lo: CodePoint::new(0).unwrap(),
                    hi: CodePoint::new(max - 1).unwrap(),
                },
                false,
            ),
        ]);
        assert_eq!(
            membership_word(&input, 0, NfaBudget::new(100, 100, 1000), &live()).unwrap(),
            Some(vec![CodePoint::new(max).unwrap()])
        );
    }

    #[test]
    fn an_original_nested_regex_refuses_a_planted_wrong_witness() {
        let input =
            system("(assert (str.in_re x (re.++ (re.comp (str.to_re \"a\")) (str.to_re \"b\"))))");
        assert!(!super::super::stab_solve::recheck_witness(
            &input,
            &[(0, word("ab"))],
            NfaBudget::unbounded(),
            &live()
        )
        .unwrap());
        assert!(super::super::stab_solve::recheck_witness(
            &input,
            &[(0, word("b"))],
            NfaBudget::unbounded(),
            &live()
        )
        .unwrap());
    }
}
