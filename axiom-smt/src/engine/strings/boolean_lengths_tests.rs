//! The length step's learning: several integer conflicts from one
//! assignment, checks over the declarations they name, and the length
//! conditions of a word conflict, which hold for every lengths that keep
//! its alignments.

use std::cell::RefCell;
use std::rc::Rc;

use super::*;
use crate::engine::lit::Var;
use crate::query::CheckLimits;

fn control() -> Rc<CheckControl> {
    Rc::new(CheckControl::new(&CheckLimits::default()))
}

fn declaration(name: &str, sort: &str) -> Declaration {
    Declaration {
        name: name.into(),
        sort: Form::Sym(sort.into()),
    }
}

fn sym(text: &str) -> Form {
    Form::atom(text)
}

fn form(head: &str, args: Vec<Form>) -> Form {
    let mut items = vec![sym(head)];
    items.extend(args);
    Form::List(items)
}

fn length(name: &str) -> Form {
    form("str.len", vec![sym(name)])
}

fn word(text: &str) -> Vec<CodePoint> {
    text.chars()
        .map(|c| CodePoint::new(u32::from(c)).unwrap())
        .collect()
}

fn deferred(forms: Vec<Form>) -> Deferred {
    Deferred {
        strings: vec![declaration("x", "String")],
        ints: vec![declaration("n", "Int")],
        forms,
        equations: Vec::new(),
        constrained: vec![false],
        fresh: word("xyz"),
        policy: IntegerPolicy::LeastFill,
        failed: (0, 0),
    }
}

#[test]
fn a_deferred_preference_keeps_the_probed_words_and_integers_together() {
    let candidate = deferred(vec![form("=", vec![sym("n"), length("x")])]);
    let mut judged = false;
    assert_eq!(
        candidate.recover(&control(), |values| {
            let values: FxHashMap<_, _> = values.into_iter().collect();
            let ConstantValue::Word(word) = &values["x"] else {
                panic!("a string model");
            };
            let ConstantValue::Int(n) = &values["n"] else {
                panic!("an integer model");
            };
            assert!(!word.is_empty());
            assert_eq!(*n, ExactInteger::from(word.len() as i64));
            judged = true;
            OriginalVerdict::True
        }),
        Some(Recovery::Sat)
    );
    assert!(judged);
}

#[test]
fn an_unsatisfiable_temporary_preference_cannot_refute_the_query() {
    let candidate = deferred(vec![form("=", vec![length("x"), sym("0")])]);
    assert_eq!(
        candidate.recover(&control(), |_| panic!(
            "no model exists under the preference"
        )),
        None
    );
    let mut candidate = deferred(Vec::new());
    candidate.failed.0 = 1;
    assert_eq!(
        candidate.recover(&control(), |_| panic!("the variable is absent")),
        None
    );
}

#[test]
fn vetoed_deferred_models_remain_candidates_with_a_finite_probe_bound() {
    let mut calls = 0;
    assert_eq!(
        deferred(Vec::new()).recover(&control(), |_| {
            calls += 1;
            OriginalVerdict::Vetoed("the original assertion is false".into())
        }),
        None
    );
    assert!(calls > 0 && calls <= LENGTH_RETRIES + 1);
}

#[test]
fn a_deferred_probe_preserves_caller_stops() {
    let token = crate::query::CancellationToken::new();
    token.cancel();
    let control = Rc::new(CheckControl::new(&CheckLimits {
        cancellation: Some(token),
        ..Default::default()
    }));
    assert_eq!(
        deferred(Vec::new()).recover(&control, |_| panic!("the caller stopped")),
        Some(Recovery::Stopped(
            crate::check_control::StopReason::Cancelled
        ))
    );
}

#[test]
fn deferred_lengths_recover_a_repeated_word_equation_after_ordinary_retries() {
    let text = r#"
        (declare-const unused String)(declare-const n Int)
        (declare-const x String)(declare-const y String)
        (assert (str.in_re x (re.union (re.* (str.to_re "a")) (str.to_re "bbbbbbbbbb"))))
        (assert (str.in_re y (re.+ (str.to_re "b"))))
        (assert (= x (str.++ y y)))
        (assert (= n (str.len y)))
    "#;
    assert_eq!(
        crate::engine::strings::driver::decide_script(text, &control()).unwrap(),
        crate::engine::strings::driver::ScriptAnswer::Sat
    );
    let impossible = format!("{text}(assert (distinct x \"bbbbbbbbbb\"))");
    assert_ne!(
        crate::engine::strings::driver::decide_script(&impossible, &control()).unwrap(),
        crate::engine::strings::driver::ScriptAnswer::Sat
    );
}

#[test]
fn deferred_regular_disequalities_try_different_lengths_and_letters() {
    let text = r#"
        (declare-const x String)(declare-const y String)
        (assert (str.in_re x (re.* (re.++ (re.* (str.to_re "GGGG")) (str.to_re "||||")))))
        (assert (str.in_re y (re.* (re.++ (re.* (str.to_re "GGGG")) (str.to_re "||||")))))
        (assert (not (= x y)))
        (assert (= (str.len x) (str.len y)))
    "#;
    assert_eq!(
        crate::engine::strings::driver::decide_script(text, &control()).unwrap(),
        crate::engine::strings::driver::ScriptAnswer::Sat
    );
}

#[test]
fn deferred_unary_disequalities_cannot_publish_a_vetoed_model() {
    let text = r#"
        (declare-const x String)(declare-const y String)
        (assert (str.in_re x (re.* (str.to_re "a"))))
        (assert (str.in_re y (re.* (str.to_re "a"))))
        (assert (not (= x y)))
        (assert (= (str.len x) (str.len y)))
    "#;
    assert!(matches!(
        crate::engine::strings::driver::decide_script(text, &control()).unwrap(),
        crate::engine::strings::driver::ScriptAnswer::Unknown(_)
    ));
}

#[test]
fn deferred_character_preferences_are_bounded_and_observe_stops() {
    let automata = [Nfa::universal().nfa().clone()];
    assert_eq!(
        preferred_letters(&automata, &[1], &[false], &[], &control()).unwrap(),
        Some(vec![CodePoint::new(0).unwrap()])
    );
    assert_eq!(
        preferred_letters(
            &automata,
            &[super::super::super::length::fixed::POSITION_BOUND + 1],
            &[false],
            &[],
            &control()
        )
        .unwrap(),
        None
    );
    assert_eq!(
        preferred_letters(&[], &[1], &[], &[], &control()).unwrap(),
        None
    );
    let empty = [Nfa::empty().nfa().clone()];
    assert_eq!(
        preferred_letters(&empty, &[0], &[true], &[], &control()).unwrap(),
        Some(vec![])
    );
    let token = crate::query::CancellationToken::new();
    token.cancel();
    let stopped = CheckControl::new(&CheckLimits {
        cancellation: Some(token),
        ..Default::default()
    });
    assert_eq!(
        preferred_letters(&automata, &[1], &[false], &[], &stopped),
        Err(crate::check_control::StopReason::Cancelled)
    );
}

#[test]
fn one_assignment_yields_a_conflict_per_independent_reason() {
    let declarations = vec![declaration("x", "String"), declaration("y", "String")];
    let (control, cache, last) = (
        control(),
        RefCell::new(LengthCache::default()),
        RefCell::new(None),
    );
    let problem = Problem {
        policy: IntegerPolicy::LeastFill,
        declarations,
        strings: 2,
        ints: 0,
        control: &control,
        cache: &cache,
        last: &last,
    };
    // Two conflicts on different variables.
    let items: Vec<(Vec<Lit>, Form)> = vec![
        (vec![Var(0).pos()], form(">", vec![length("x"), sym("5")])),
        (vec![Var(1).pos()], form("<", vec![length("x"), sym("3")])),
        (vec![Var(2).pos()], form(">", vec![length("y"), sym("5")])),
        (vec![Var(3).pos()], form("<", vec![length("y"), sym("3")])),
    ];
    let cores = problem.cores(&items);
    assert!(cores.len() >= 2, "{cores:?}");
    assert!(
        cores.contains(&vec![Var(0).pos(), Var(1).pos()]),
        "{cores:?}"
    );
    assert!(
        cores.contains(&vec![Var(2).pos(), Var(3).pos()]),
        "{cores:?}"
    );
}

#[test]
fn a_check_reads_the_declarations_its_assertions_name() {
    let declarations = vec![
        declaration("x", "String"),
        declaration("y", "String"),
        declaration("n", "Int"),
    ];
    let (control, cache, last) = (
        control(),
        RefCell::new(LengthCache::default()),
        RefCell::new(None),
    );
    let problem = Problem {
        policy: IntegerPolicy::LeastFill,
        declarations,
        strings: 2,
        ints: 1,
        control: &control,
        cache: &cache,
        last: &last,
    };
    let unsat = vec![
        form(">", vec![length("x"), sym("n")]),
        form("<", vec![length("x"), sym("1")]),
        form(">=", vec![sym("n"), sym("0")]),
    ];
    assert!(problem.unsat(unsat, &CORE_BUDGETS));
    let sat = vec![form(">", vec![length("y"), sym("n")])];
    assert!(!problem.unsat(sat, &CORE_BUDGETS));
    // A check the integer step cannot read is no conflict.
    let unread = vec![form(">", vec![length("z"), sym("1")])];
    assert!(!problem.unsat(unread, &CORE_BUDGETS));
}

#[test]
fn a_word_conflict_is_explained_for_every_lengths_that_keep_its_alignments() {
    // x = p ++ "b" ++ q and x = r ++ "E" ++ s clash when |p| = |r|.
    let strings = vec![
        declaration("x", "String"),
        declaration("p", "String"),
        declaration("q", "String"),
        declaration("r", "String"),
        declaration("s", "String"),
    ];
    let equations = vec![
        (
            vec![Piece::Var(0)],
            vec![Piece::Var(1), Piece::Word(word("b")), Piece::Var(2)],
        ),
        (
            vec![Piece::Var(0)],
            vec![Piece::Var(3), Piece::Word(word("E")), Piece::Var(4)],
        ),
    ];
    let steps = explained_conflict(&[2, 0, 1, 0, 1], &equations)
        .unwrap()
        .expect("a clash");
    let conditions = alignment_conditions(&steps, &equations, &strings);
    let holds = |lengths: [u64; 5]| {
        let values: Vec<ExactInteger> = lengths
            .iter()
            .map(|&n| ExactInteger::from(n as i64))
            .collect();
        let known = known_values(&strings, &[], &values);
        conditions
            .iter()
            .map(|c| comparison_value(c, &known))
            .collect::<Vec<_>>()
    };
    // Other lengths with the two letters at one index: every condition holds.
    assert!(
        holds([7, 3, 3, 3, 3]).iter().all(|&v| v == Some(true)),
        "{conditions:?}"
    );
    // The letters at one index past the end of x: some condition fails.
    assert!(
        holds([1, 3, 0, 3, 0]).contains(&Some(false)),
        "{conditions:?}"
    );
    // The letters at different indices: some condition fails.
    assert!(
        holds([7, 2, 4, 3, 3]).contains(&Some(false)),
        "{conditions:?}"
    );
}

#[test]
fn long_alignment_chains_keep_unique_conditions_in_first_seen_order() {
    let strings = vec![declaration("x", "String")];
    let equations = vec![(
        vec![Piece::Var(0), Piece::Word(word("b"))],
        vec![Piece::Word(word("a")), Piece::Var(0)],
    )];
    let steps = explained_conflict(&[512], &equations)
        .unwrap()
        .expect("the distinct endpoint letters meet");
    assert!(steps.len() > 512);
    let conditions = alignment_conditions(&steps, &equations, &strings);
    assert!(conditions.len() > 512);
    let repeated: Vec<_> = steps.iter().chain(&steps).cloned().collect();
    assert_eq!(
        alignment_conditions(&repeated, &equations, &strings),
        conditions
    );
    assert_eq!(
        conditions.iter().collect::<FxHashSet<_>>().len(),
        conditions.len()
    );
    for (length, expected) in [(511, false), (512, true), (513, false)] {
        let known = known_values(&strings, &[], &[length.into()]);
        assert_eq!(
            conditions
                .iter()
                .all(|condition| comparison_value(condition, &known) == Some(true)),
            expected
        );
    }
}

#[test]
fn a_word_conflict_retries_other_lengths_before_it_is_learned() {
    // The first lengths put "b" at the start of x, where "E" is; other
    // lengths of the same assignment have words.
    let strings: Vec<Declaration> = ["x", "p", "q", "r", "s"]
        .iter()
        .map(|name| declaration(name, "String"))
        .collect();
    let equation = |a: &str, letter: &str, b: &str| Queried {
        literals: Vec::new(),
        form: form(
            "=",
            vec![
                sym("x"),
                form("str.++", vec![sym(a), Form::Str(word(letter)), sym(b)]),
            ],
        ),
        integer: false,
    };
    let mut queried = vec![equation("p", "b", "q"), equation("r", "E", "s")];
    queried.push(Queried {
        literals: Vec::new(),
        form: form("=", vec![length("r"), sym("0")]),
        integer: true,
    });
    let (control, cache, last) = (
        control(),
        RefCell::new(LengthCache::default()),
        RefCell::new(None),
    );
    let attempt = Attempt {
        last,
        ..Attempt::default()
    };
    let outcome = round(
        &strings,
        &[],
        &queried,
        &word("c"),
        &cache,
        &attempt,
        &control,
    );
    let kind = match &outcome {
        Round::Model { words, .. } => format!("model {words:?}"),
        Round::Conflict(c) => format!("conflict {c:?}"),
        Round::Exclusion {
            literals,
            conditions,
        } => format!("exclusion {literals:?} {conditions:?}"),
        Round::Declined(r) => format!("declined {r}"),
        Round::Stopped => "stopped".into(),
        Round::Recovered(recovery) => format!("{recovery:?}"),
    };
    assert!(matches!(outcome, Round::Model { .. }), "{kind}");
}

#[test]
fn a_word_conflict_no_retry_escapes_is_learned_as_its_explanation() {
    // "b" and "E" both start x at every lengths.
    let strings: Vec<Declaration> = ["x", "q", "s"]
        .iter()
        .map(|name| declaration(name, "String"))
        .collect();
    let equation = |letter: &str, rest: &str, literal: u32| Queried {
        literals: vec![Var(literal).pos()],
        form: form(
            "=",
            vec![
                sym("x"),
                form("str.++", vec![Form::Str(word(letter)), sym(rest)]),
            ],
        ),
        integer: false,
    };
    let queried = vec![equation("b", "q", 0), equation("E", "s", 1)];
    let (control, cache, last) = (
        control(),
        RefCell::new(LengthCache::default()),
        RefCell::new(None),
    );
    let attempt = Attempt {
        last,
        ..Attempt::default()
    };
    let outcome = round(
        &strings,
        &[],
        &queried,
        &word("c"),
        &cache,
        &attempt,
        &control,
    );
    let Round::Exclusion { literals, .. } = outcome else {
        panic!("not an exclusion");
    };
    assert_eq!(literals, vec![Var(0).pos(), Var(1).pos()]);
}

#[test]
fn extra_conflicts_spend_at_most_the_first_ones_share() {
    let names = ["a", "b", "c", "d", "e"];
    let declarations: Vec<Declaration> = names.iter().map(|n| declaration(n, "String")).collect();
    let (control, cache, last) = (
        control(),
        RefCell::new(LengthCache::default()),
        RefCell::new(None),
    );
    let problem = Problem {
        policy: IntegerPolicy::LeastFill,
        declarations,
        strings: names.len(),
        ints: 0,
        control: &control,
        cache: &cache,
        last: &last,
    };
    // Five conflicts on five variables.
    let items: Vec<(Vec<Lit>, Form)> = names
        .iter()
        .zip(0u32..)
        .flat_map(|(n, i)| {
            [
                (vec![Var(2 * i).pos()], form(">", vec![length(n), sym("5")])),
                (
                    vec![Var(2 * i + 1).pos()],
                    form("<", vec![length(n), sym("3")]),
                ),
            ]
        })
        .collect();
    let cores = problem.cores(&items);
    // The first's deletion leaves room for one further deletion only.
    assert_eq!(cores.len(), 2, "{cores:?}");
}

#[test]
fn a_failed_membership_word_recovers_or_resumes_the_original_lengths() {
    let strings = vec![declaration("x", "String"), declaration("y", "String")];
    let queried = vec![
        Queried {
            literals: Vec::new(),
            integer: false,
            form: form(
                "=",
                vec![
                    sym("x"),
                    form("str.++", vec![sym("y"), Form::Str(word("a"))]),
                ],
            ),
        },
        Queried {
            literals: Vec::new(),
            integer: false,
            form: form(
                "str.in_re",
                vec![
                    sym("x"),
                    form(
                        "re.comp",
                        vec![form("str.to_re", vec![Form::Str(word("a"))])],
                    ),
                ],
            ),
        },
    ];
    let control = control();
    let mut primary_hint = None;
    for original in [None, Some("(assert false)"), Some("(assert true)")] {
        let lowered = super::super::super::script::lower_script(
            original.unwrap_or("(assert true)"),
            &control,
        )
        .unwrap();
        let recovery = LengthSearch::new(&lowered, &control);
        let attempt = Attempt {
            recovery: original.map(|_| &recovery),
            ..Attempt::default()
        };
        let result = round(
            &strings,
            &[],
            &queried,
            &word("b"),
            &RefCell::new(LengthCache::default()),
            &attempt,
            &control,
        );
        if original == Some("(assert true)") {
            assert!(matches!(result, Round::Recovered(Recovery::Sat)));
        } else {
            assert!(matches!(result, Round::Model { .. }));
            if original.is_none() {
                primary_hint = attempt.last.into_inner();
            } else {
                assert_eq!(attempt.last.into_inner(), primary_hint);
            }
        }
    }
}

#[test]
fn a_letter_conflict_does_not_start_whole_script_recovery() {
    let control = control();
    let lowered = super::super::super::script::lower_script("(assert true)", &control).unwrap();
    let recovery = LengthSearch::new(&lowered, &control);
    let attempt = Attempt {
        recovery: Some(&recovery),
        ..Attempt::default()
    };
    let queried: Vec<Queried> = ["a", "b"]
        .iter()
        .enumerate()
        .map(|(i, letter)| Queried {
            literals: vec![Var(i as u32).pos()],
            form: form("=", vec![sym("x"), Form::Str(word(letter))]),
            integer: false,
        })
        .collect();
    let result = round(
        &[declaration("x", "String")],
        &[],
        &queried,
        &word("c"),
        &RefCell::new(LengthCache::default()),
        &attempt,
        &control,
    );
    assert!(matches!(result, Round::Exclusion { .. }));
    assert_eq!(recovery.recover(), Some(Recovery::Sat));
}

#[test]
fn core_deletion_finishes_over_a_large_irreducible_cycle() {
    let declarations = (0..33)
        .map(|i| declaration(&format!("n{i}"), "Int"))
        .collect();
    let (control, cache, last) = (
        control(),
        RefCell::new(LengthCache::default()),
        RefCell::new(None),
    );
    let problem = Problem {
        policy: IntegerPolicy::LeastFill,
        declarations,
        strings: 0,
        ints: 33,
        control: &control,
        cache: &cache,
        last: &last,
    };
    let mut items: Vec<_> = (0..33)
        .map(|i| {
            (
                vec![Var(i).pos()],
                form(
                    if i == 32 { "<" } else { "<=" },
                    vec![sym(&format!("n{i}")), sym(&format!("n{}", (i + 1) % 33))],
                ),
            )
        })
        .collect();
    items.push((vec![Var(33).pos()], form("<=", vec![sym("n0"), sym("n0")])));
    let mut checks = 0;
    let core = problem.core(
        &items,
        (0..items.len()).collect(),
        &mut checks,
        &problem.core_budgets(items.len()),
    );
    assert_eq!(core, (0..33).collect::<Vec<_>>());
    assert!(checks > 64);
}

#[test]
fn spent_core_work_keeps_an_unsatisfiable_support_and_the_parent_live() {
    let items = vec![
        (vec![Var(0).pos()], form(">", vec![length("x"), sym("5")])),
        (vec![Var(1).pos()], form("<", vec![length("x"), sym("3")])),
        (vec![Var(2).pos()], form(">", vec![length("y"), sym("5")])),
        (vec![Var(3).pos()], form("<", vec![length("y"), sym("3")])),
    ];
    for work in [0, 1, 256, CORE_WORK] {
        let (control, cache, last) = (
            control(),
            RefCell::new(LengthCache::default()),
            RefCell::new(None),
        );
        let problem = Problem {
            policy: IntegerPolicy::LeastFill,
            declarations: vec![declaration("x", "String"), declaration("y", "String")],
            strings: 2,
            ints: 0,
            control: &control,
            cache: &cache,
            last: &last,
        };
        assert!(problem.unsat(
            items.iter().map(|(_, f)| f.clone()).collect(),
            &LENGTH_BUDGETS
        ));
        let found = problem.cores_with_work(&items, work);
        assert!(!found.is_empty());
        if work == 0 {
            assert_eq!(
                found,
                vec![(0..4).map(|i| Var(i).pos()).collect::<Vec<_>>()]
            );
        }
        for core in found {
            assert!(
                [0, 2]
                    .into_iter()
                    .any(|i| { core.contains(&Var(i).pos()) && core.contains(&Var(i + 1).pos()) }),
                "{core:?}"
            );
        }
        assert_eq!(control.poll(), Ok(()));
        assert!(!control.work_exhausted());
    }
}

#[test]
fn optional_core_work_preserves_global_cancellation_and_deadlines() {
    use crate::check_control::StopReason;
    use std::time::Duration;

    let token = crate::query::CancellationToken::new();
    token.cancel();
    let cancelled = CheckControl::new(&CheckLimits {
        cancellation: Some(token),
        ..Default::default()
    });
    let timed = CheckControl::with_test_clock(
        &CheckLimits {
            timeout: Some(Duration::from_secs(1)),
            ..Default::default()
        },
        || Duration::from_secs(2),
    );
    let items = vec![
        (vec![Var(0).pos()], form(">", vec![length("x"), sym("5")])),
        (vec![Var(1).pos()], form("<", vec![length("x"), sym("3")])),
    ];
    for (stopped, expected) in [
        (cancelled, StopReason::Cancelled),
        (timed, StopReason::TimedOut),
    ] {
        let (control, cache, last) = (
            Rc::new(stopped),
            RefCell::new(LengthCache::default()),
            RefCell::new(None),
        );
        let problem = Problem {
            policy: IntegerPolicy::LeastFill,
            declarations: vec![declaration("x", "String")],
            strings: 1,
            ints: 0,
            control: &control,
            cache: &cache,
            last: &last,
        };
        assert_eq!(
            problem.cores_with_work(&items, CORE_WORK),
            vec![vec![Var(0).pos(), Var(1).pos()]]
        );
        assert_eq!(control.poll(), Err(expected));
    }
}

#[test]
fn optional_core_shrinking_preserves_boolean_length_answers() {
    let prefix = r#"
        (declare-const x String)
        (assert (> (str.len x) 2))
    "#;
    for (other_length, expected) in [
        (1, crate::engine::strings::driver::ScriptAnswer::Unsat),
        (3, crate::engine::strings::driver::ScriptAnswer::Sat),
    ] {
        let text =
            format!("{prefix}(assert (or (= (str.len x) 0) (= (str.len x) {other_length})))");
        assert_eq!(
            crate::engine::strings::driver::decide_script(&text, &control()).unwrap(),
            expected
        );
    }
}
