//! Behavioral checks for reachable membership products and their caller bounds.

use super::*;
use crate::engine::nfa::operations::membership;
use crate::engine::nfa::NfaBound;
use crate::query::{CancellationToken, CheckLimits};

fn live() -> CheckControl {
    CheckControl::new(&CheckLimits::default())
}

fn word(text: &str) -> Vec<CodePoint> {
    text.chars()
        .map(|c| CodePoint::new(u32::from(c)).unwrap())
        .collect()
}

fn system(assertions: &str) -> System {
    super::super::stab_reader::read_text(&format!(
        "(set-logic QF_S)\n(declare-const x String)\n{assertions}\n(check-sat)\n"
    ))
    .unwrap()
}

fn literal(text: &str) -> Nfa {
    Nfa::literal(&word(text)).nfa().clone()
}

#[test]
fn positive_acceptance_requires_every_component() {
    let languages = vec![(literal("a"), true), (literal("b"), true)];
    assert_eq!(
        product_word(&languages, NfaBudget::unbounded(), &live()).unwrap(),
        None
    );
    let languages = vec![(Nfa::epsilon().nfa().clone(), true), (literal("a"), true)];
    assert_eq!(
        product_word(&languages, NfaBudget::unbounded(), &live()).unwrap(),
        None
    );
}

#[test]
fn negative_acceptance_uses_the_complete_sink() {
    let input = system("(assert (str.in_re x (re.union (str.to_re \"a\") (str.to_re \"b\"))))\n(assert (not (str.in_re x (str.to_re \"a\"))))");
    assert_eq!(
        membership_word(&input, 0, NfaBudget::unbounded(), &live()).unwrap(),
        Some(word("b"))
    );
}

#[test]
fn a_negative_language_alone_keeps_missing_letters() {
    let input = system("(assert (not (str.in_re x (str.to_re \"\"))))");
    let found = membership_word(&input, 0, NfaBudget::unbounded(), &live())
        .unwrap()
        .unwrap();
    assert!(!found.is_empty());
}

#[test]
fn all_start_tuples_are_searched() {
    let mut builder = NfaBuilder::unbounded(NfaSource::Mathematical);
    let dead = builder.add_state().unwrap();
    let start = builder.add_state().unwrap();
    let end = builder.add_state().unwrap();
    builder.set_start(dead).unwrap();
    builder.set_start(start).unwrap();
    builder.set_accepting(end).unwrap();
    builder.add_labelled(start, 97, 97, end).unwrap();
    let multiple_starts = builder.freeze().unwrap();
    let languages = vec![(multiple_starts.clone(), true), (literal("a"), true)];
    assert_eq!(
        product_word(&languages, NfaBudget::unbounded(), &live()).unwrap(),
        Some(word("a"))
    );
    let languages = vec![(literal("a"), true), (multiple_starts, true)];
    assert_eq!(
        product_word(&languages, NfaBudget::unbounded(), &live()).unwrap(),
        Some(word("a"))
    );
}

#[test]
fn epsilon_moves_preserve_their_other_coordinates() {
    let mut builder = NfaBuilder::unbounded(NfaSource::Mathematical);
    let start = builder.add_state().unwrap();
    let mid = builder.add_state().unwrap();
    let end = builder.add_state().unwrap();
    builder.set_start(start).unwrap();
    builder.set_accepting(end).unwrap();
    builder.add_epsilon(start, mid).unwrap();
    builder.add_labelled(mid, 97, 97, end).unwrap();
    let epsilon = builder.freeze().unwrap();
    let languages = vec![(epsilon.clone(), true), (literal("a"), true)];
    assert_eq!(
        product_word(&languages, NfaBudget::unbounded(), &live()).unwrap(),
        Some(word("a"))
    );
    let languages = vec![(literal("a"), true), (epsilon, true)];
    assert_eq!(
        product_word(&languages, NfaBudget::unbounded(), &live()).unwrap(),
        Some(word("a"))
    );
}

#[test]
fn interval_overlap_keeps_the_upper_letter() {
    let range = Nfa::range(CodePoint::new(97).unwrap(), CodePoint::new(122).unwrap());
    let languages = vec![(range.nfa().clone(), true), (literal("z"), true)];
    assert_eq!(
        product_word(&languages, NfaBudget::unbounded(), &live()).unwrap(),
        Some(word("z"))
    );
}

#[test]
fn disjoint_intervals_have_no_product_edge() {
    let languages = vec![(literal("a"), true), (literal("z"), true)];
    assert_eq!(
        product_word(&languages, NfaBudget::unbounded(), &live()).unwrap(),
        None
    );
}

#[test]
fn tuple_identity_keeps_both_coordinates() {
    let input = system("(assert (str.in_re x (re.union (str.to_re \"ab\") (str.to_re \"ac\"))))\n(assert (str.in_re x (str.to_re \"ac\")))");
    assert_eq!(
        membership_word(&input, 0, NfaBudget::unbounded(), &live()).unwrap(),
        Some(word("ac"))
    );
    assert_eq!(
        product_word(
            &[
                (Nfa::universal().nfa().clone(), true),
                (literal("ac"), true)
            ],
            NfaBudget::unbounded(),
            &live()
        )
        .unwrap(),
        Some(word("ac"))
    );
}

#[test]
fn product_paths_reconstruct_in_forward_order() {
    let languages = vec![(literal("abz"), true), (literal("abz"), true)];
    assert_eq!(
        product_word(&languages, NfaBudget::unbounded(), &live()).unwrap(),
        Some(word("abz"))
    );
}

#[test]
fn an_empty_component_exhausts_the_product() {
    let languages = vec![(Nfa::empty().nfa().clone(), true), (literal("a"), true)];
    assert_eq!(
        product_word(&languages, NfaBudget::unbounded(), &live()).unwrap(),
        None
    );
}

#[test]
fn work_exhaustion_cannot_close_a_membership() {
    assert!(matches!(
        product_word(
            &[(literal("abc"), true)],
            NfaBudget::new(100, 100, 4),
            &live()
        ),
        Err(NfaError::Incomplete {
            bound: NfaBound::Work,
            ..
        })
    ));
    assert!(matches!(
        product_word(
            &[(literal("a"), true)],
            NfaBudget::new(100, 100, 8),
            &live()
        ),
        Err(NfaError::Incomplete {
            bound: NfaBound::Work,
            ..
        })
    ));
}

#[test]
fn state_and_edge_exhaustion_remain_incomplete() {
    let languages = vec![(literal("abc"), true)];
    for (budget, expected) in [
        (NfaBudget::new(1, 100, 1000), NfaBound::States),
        (NfaBudget::new(100, 0, 1000), NfaBound::Edges),
    ] {
        assert!(
            matches!(product_word(&languages, budget, &live()), Err(NfaError::Incomplete { bound, .. }) if bound == expected)
        );
    }
}

#[test]
fn cancellation_is_preserved() {
    let token = CancellationToken::new();
    token.cancel();
    let control = CheckControl::new(&CheckLimits {
        cancellation: Some(token),
        ..CheckLimits::default()
    });
    assert!(matches!(
        product_word(&[(literal("a"), true)], NfaBudget::unbounded(), &control),
        Err(NfaError::Stopped(_))
    ));
}

#[test]
fn a_witness_avoids_the_full_cartesian_product() {
    let a = literal(&"a".repeat(100));
    let languages = vec![(a.clone(), true), (a, true)];
    assert_eq!(
        product_word(&languages, NfaBudget::new(200, 200, 2500), &live()).unwrap(),
        Some(word(&"a".repeat(100)))
    );
}

#[test]
fn all_three_components_share_each_letter() {
    let languages = vec![
        (literal("ab"), true),
        (literal("ab"), true),
        (literal("ac"), true),
    ];
    assert_eq!(
        product_word(&languages, NfaBudget::unbounded(), &live()).unwrap(),
        None
    );
}

#[test]
fn equal_languages_need_only_the_reachable_difference() {
    let a = literal(&"a".repeat(100));
    assert_eq!(
        difference_word(&a, &a, NfaBudget::new(200, 2000, 5000), &live()).unwrap(),
        None
    );
}

#[test]
fn determinized_segments_bound_repeated_intersections() {
    let mut builder = NfaBuilder::unbounded(NfaSource::Mathematical);
    let states: Vec<_> = (0..5).map(|_| builder.add_state().unwrap()).collect();
    builder.set_start(states[0]).unwrap();
    builder.set_accepting(states[0]).unwrap();
    for &state in &states {
        for &target in &states {
            builder.add_labelled(state, 97, 97, target).unwrap();
        }
    }
    let aut = vec![builder.freeze().unwrap(), Nfa::universal().nfa().clone()];
    let refined = super::super::stab_product::refine(
        &[super::super::stab::Piece::Var(0)],
        &[super::super::stab::Piece::Var(1)],
        &aut,
        NfaBudget::new(20, 1000, 10000),
        &live(),
    )
    .unwrap();
    assert!(!refined.auts.is_empty());
    for assignment in refined.auts {
        assert_eq!(assignment[0].contents().state_count(), 3);
        assert!(membership(
            &assignment[0],
            &word("aaa"),
            &NfaBudget::unbounded(),
            &live()
        )
        .unwrap());
        assert!(!membership(&assignment[0], &word("b"), &NfaBudget::unbounded(), &live()).unwrap());
    }
}

#[test]
fn negative_and_positive_memberships_close_by_empty_variable() {
    let input = system(
        "(assert (str.in_re x (str.to_re \"a\")))\n(assert (not (str.in_re x (str.to_re \"a\"))))",
    );
    let answer =
        super::super::stab::decide_system(&input, NfaBudget::unbounded(), &live()).unwrap();
    assert!(
        matches!(answer, super::super::stab::Answer::Unsat { closures, .. } if closures == vec![super::super::stab::BranchClosure::EmptyVariable { variable: 0 }])
    );
}

#[test]
fn small_language_products_match_the_existing_boolean_operations() {
    use crate::engine::nfa::boolean::{difference, emptiness, intersection};
    let mut operands = vec![
        Nfa::empty().nfa().clone(),
        Nfa::epsilon().nfa().clone(),
        Nfa::universal().nfa().clone(),
    ];
    operands.extend([literal("a"), literal("b"), literal("ab"), literal("ba")]);
    let budget = NfaBudget::unbounded();
    for a in &operands {
        for b in &operands {
            for positive in [false, true] {
                let expected = if positive {
                    intersection(a, b, &budget, &live()).unwrap()
                } else {
                    difference(a, b, &budget, &live()).unwrap()
                };
                let right = if positive {
                    b.clone()
                } else {
                    determinize(b, &budget, &live()).unwrap().nfa().clone()
                };
                let actual =
                    product_word(&[(a.clone(), true), (right, positive)], budget, &live()).unwrap();
                assert_eq!(
                    actual.is_some(),
                    emptiness(expected.nfa(), &budget, &live())
                        .unwrap()
                        .is_some()
                );
                if let Some(w) = actual {
                    assert!(membership(a, &w, &budget, &live()).unwrap());
                    assert_eq!(membership(b, &w, &budget, &live()).unwrap(), positive);
                }
            }
        }
    }
}

#[test]
fn empty_memberships_fit_one_product_state() {
    assert_eq!(
        product_word(&[], NfaBudget::new(1, 0, 10), &live()).unwrap(),
        Some(vec![])
    );
}

#[test]
fn a_stop_during_tuple_expansion_is_preserved() {
    use std::cell::Cell;
    use std::rc::Rc;
    use std::time::Duration;
    let armed = Rc::new(Cell::new(false));
    let reads = Rc::new(Cell::new(0));
    let active = armed.clone();
    let count = reads.clone();
    let control = CheckControl::with_test_clock(
        &CheckLimits {
            timeout: Some(Duration::from_secs(1)),
            ..CheckLimits::default()
        },
        move || {
            if !active.get() {
                return Duration::ZERO;
            }
            count.set(count.get() + 1);
            if count.get() >= 5 {
                Duration::from_secs(2)
            } else {
                Duration::ZERO
            }
        },
    );
    let mut meter = Meter::new(NfaBudget::unbounded(), &control).unwrap();
    let mut arena = Arena::new();
    let root = arena
        .import(
            &RegExpr::ToRe {
                word: word("abcdefgh"),
            },
            &mut meter,
        )
        .unwrap();
    let search = search(arena, meter, false);
    armed.set(true);
    assert!(matches!(
        search.run(vec![(vec![root], true)]),
        Err(NfaError::Stopped(
            crate::check_control::StopReason::TimedOut
        ))
    ));
    assert_eq!(reads.get(), 5);
}

#[test]
fn the_work_meter_refuses_before_the_next_unit() {
    let control = live();
    let mut meter = Meter::new(NfaBudget::new(10, 10, 4), &control).unwrap();
    assert!(matches!(
        meter.charge_many(4),
        Err(NfaError::Incomplete {
            bound: NfaBound::Work,
            ..
        })
    ));
}

#[test]
fn subset_pruning_keeps_the_less_constrained_suffix() {
    let input = system(
        r#"(assert (str.in_re x (re.++ (re.union (str.to_re "a") (str.to_re "b")) (str.to_re "c"))))
(assert (not (str.in_re x (str.to_re "ac"))))"#,
    );
    assert_eq!(
        membership_word(&input, 0, NfaBudget::unbounded(), &live()).unwrap(),
        Some(word("bc"))
    );
}

#[test]
fn exact_languages_preserve_prefixes_with_dominated_suffixes() {
    let input = system(
        r#"(assert (str.in_re x (re.++ (re.union (str.to_re "a") (str.to_re "b")) (re.union (str.to_re "a") (str.to_re "c")))))
(assert (not (str.in_re x (str.to_re "ac"))))"#,
    );
    let budget = NfaBudget::unbounded();
    let language = membership_language(&input, 0, budget, &live()).unwrap();
    for text in ["aa", "ba", "bc"] {
        assert!(
            membership(&language, &word(text), &budget, &live()).unwrap(),
            "{text}"
        );
    }
    assert!(!membership(&language, &word("ac"), &budget, &live()).unwrap());
}

#[test]
fn right_hand_epsilon_closures_include_both_sides_of_a_letter() {
    let mut builder = NfaBuilder::unbounded(NfaSource::Mathematical);
    let states: Vec<_> = (0..4).map(|_| builder.add_state().unwrap()).collect();
    builder.set_start(states[0]).unwrap();
    builder.set_accepting(states[3]).unwrap();
    builder.add_epsilon(states[0], states[1]).unwrap();
    builder.add_epsilon(states[1], states[0]).unwrap();
    builder.add_labelled(states[1], 97, 97, states[2]).unwrap();
    builder.add_epsilon(states[2], states[3]).unwrap();
    let right = builder.freeze().unwrap();
    assert_eq!(
        difference_word(&literal("a"), &right, NfaBudget::unbounded(), &live()).unwrap(),
        None
    );
}

/// Evaluates derivatives on one finite word without exploring the infinite language.
fn derivative_membership(expr: &RegExpr, text: &str) -> bool {
    let control = live();
    let mut meter = Meter::new(NfaBudget::unbounded(), &control).unwrap();
    let mut arena = Arena::new();
    let mut states = vec![arena.import(expr, &mut meter).unwrap()];
    for c in word(text) {
        let mut next = Vec::new();
        for state in states {
            next.extend(arena.derive(state, c.as_u32(), &mut meter).unwrap());
        }
        next.sort_unstable();
        next.dedup();
        states = next;
    }
    states.into_iter().any(|state| arena.nullable(state))
}

#[test]
fn nullable_loops_keep_padding_and_reversed_bounds_empty() {
    let base = RegExpr::Opt(Box::new(RegExpr::ToRe { word: word("a") }));
    let looped = RegExpr::Loop {
        base: Box::new(base.clone()),
        lower: 2,
        upper: 3,
    };
    for text in ["", "a", "aa", "aaa"] {
        assert!(derivative_membership(&looped, text), "{text}");
    }
    assert!(!derivative_membership(&looped, "aaaa"));
    let reversed = RegExpr::Loop {
        base: Box::new(base),
        lower: 2,
        upper: 1,
    };
    for text in ["", "a", "aa"] {
        assert!(!derivative_membership(&reversed, text), "{text}");
    }
}

#[test]
fn nullable_loop_normalization_closes_without_unrolling_the_lower_bound() {
    let base = Box::new(RegExpr::Opt(Box::new(RegExpr::ToRe { word: word("a") })));
    let input = System {
        nvars: 1,
        equations: vec![],
        memberships: vec![
            super::super::stab::Membership {
                idx: 0,
                var: 0,
                positive: true,
                expr: RegExpr::Loop {
                    base: base.clone(),
                    lower: 100_000,
                    upper: 200_000,
                },
            },
            super::super::stab::Membership {
                idx: 1,
                var: 0,
                positive: false,
                expr: RegExpr::Loop {
                    base,
                    lower: 0,
                    upper: 200_000,
                },
            },
        ],
    };
    assert_eq!(
        membership_word(&input, 0, NfaBudget::new(100, 100, 500), &live()).unwrap(),
        None
    );
}

#[test]
fn complement_derivatives_negate_the_union_of_partial_residuals() {
    let input = system(
        r#"(assert (str.in_re x (re.++ (str.to_re "x") (re.comp (re.union (str.to_re "a") (str.to_re "aa"))) (str.to_re "y"))))"#,
    );
    let expr = &input.memberships[0].expr;
    for text in ["xay", "xaay"] {
        assert!(!derivative_membership(expr, text), "{text}");
    }
    for text in ["xy", "xby", "xaaay"] {
        assert!(derivative_membership(expr, text), "{text}");
    }
}

#[test]
fn deep_derivatives_use_an_explicit_stack() {
    let mut expr = RegExpr::ToRe { word: word("a") };
    for _ in 0..2_000 {
        expr = RegExpr::Star(Box::new(RegExpr::Comp(Box::new(expr))));
    }
    assert!(derivative_membership(&expr, "a"));
}

#[test]
fn original_membership_checks_honor_the_work_bound() {
    let expr = RegExpr::Comp(Box::new(RegExpr::ToRe { word: word("a") }));
    assert!(matches!(
        super::super::stab_validate::membership(
            &expr,
            &word("b"),
            NfaBudget::new(100, 100, 8),
            &live()
        ),
        Err(NfaError::Incomplete {
            bound: NfaBound::Work,
            ..
        })
    ));
}

#[test]
fn equal_nfa_contents_share_residuals_across_source_facets() {
    let first = literal(&"a".repeat(100));
    let second = Nfa::frozen(first.contents().clone(), NfaSource::Occurrence(7))
        .expect("a small identity is reserved");
    assert_eq!(
        product_word(
            &[(first, true), (second, true)],
            NfaBudget::new(200, 200, 2500),
            &live()
        )
        .unwrap(),
        Some(word(&"a".repeat(100)))
    );
}

#[test]
fn shared_nullable_derivatives_keep_all_concatenation_positions() {
    let part = RegExpr::Star(Box::new(RegExpr::Comp(Box::new(RegExpr::ToRe {
        word: word("a"),
    }))));
    let expr = RegExpr::Concat {
        e0: Box::new(part.clone()),
        e1: Box::new(part),
    };
    for text in ["", "b", "bb", "aa", "ab", "ba"] {
        assert!(derivative_membership(&expr, text), "{text}");
    }
    assert!(!derivative_membership(&expr, "a"));
}

#[test]
fn nested_boolean_residuals_keep_their_original_languages() {
    let cases: &[(&str, &[&str], &[&str])] = &[
        (
            r#"(re.++ (re.inter (re.union (re.union (str.to_re "a") (str.to_re "b")) (str.to_re "d")) (re.union (str.to_re "a") (str.to_re "c"))) (str.to_re "z"))"#,
            &["az"],
            &["", "a", "bz", "cz", "dz"],
        ),
        (
            r#"(re.++ (re.union (re.inter re.allchar (re.range "a" "b")) (str.to_re "c")) (str.to_re "z"))"#,
            &["az", "bz", "cz"],
            &["", "a", "dz"],
        ),
        (
            r#"(re.* (re.diff (re.union (str.to_re "a") (str.to_re "b")) (str.to_re "b")))"#,
            &["", "a", "aa", "aaa"],
            &["b", "ab", "ba"],
        ),
        (
            r#"(re.++ ((_ re.loop 2 3) (re.opt (str.to_re "a"))) (str.to_re "z"))"#,
            &["z", "az", "aaz", "aaaz"],
            &["", "a", "aaaaz", "bz"],
        ),
    ];
    let budget = NfaBudget::unbounded();
    for &(regex, yes, no) in cases {
        let input = system(&format!("(assert (str.in_re x {regex}))"));
        let expr = &input.memberships[0].expr;
        let language = membership_language(&input, 0, budget, &live()).unwrap();
        for (text, expected) in yes
            .iter()
            .map(|&s| (s, true))
            .chain(no.iter().map(|&s| (s, false)))
        {
            assert_eq!(
                derivative_membership(expr, text),
                expected,
                "{regex}, {text}"
            );
            assert_eq!(
                membership(&language, &word(text), &budget, &live()).unwrap(),
                expected,
                "{regex}, {text}"
            );
            assert_eq!(
                super::super::stab_validate::membership(expr, &word(text), budget, &live())
                    .unwrap(),
                expected,
                "{regex}, {text}"
            );
        }
    }
}

#[test]
fn materialized_local_minterms_stop_after_the_upper_endpoint() {
    let budget = NfaBudget::unbounded();
    for regex in [r#"(re.range "a" "b")"#, r#"(str.to_re "b")"#] {
        let input = system(&format!("(assert (str.in_re x {regex}))"));
        let language = membership_language(&input, 0, budget, &live()).unwrap();
        assert!(membership(&language, &word("b"), &budget, &live()).unwrap());
        for text in ["c", "z"] {
            assert!(
                !membership(&language, &word(text), &budget, &live()).unwrap(),
                "{regex}: {text}"
            );
        }
    }
}
