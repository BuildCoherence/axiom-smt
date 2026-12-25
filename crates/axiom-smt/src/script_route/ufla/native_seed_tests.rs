use super::*;
use crate::query::{CancellationToken, CheckLimits};
use crate::reader::SExpr;

fn control() -> Rc<CheckControl> {
    Rc::new(CheckControl::new(&CheckLimits::default()))
}

fn read_script(source: &str) -> Script {
    let mut reader = FormReader::new("finite seed");
    reader.feed(source.as_bytes()).unwrap();
    reader.finish();
    let mut forms: Vec<SExpr> = Vec::new();
    while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
        forms.push(form.to_sexpr());
    }
    super::super::super::term::read(&forms.iter().collect::<Vec<_>>(), false).unwrap()
}

const TRIANGLE: &str = "(declare-fun f (Int) Int)\
    (assert (= (f 99) 42))\
    (assert (or (= (f 0) 3) (= (f 0) 7)))\
    (assert (or (= (f 1) 3) (= (f 1) 7)))\
    (assert (or (= (f 2) 3) (= (f 2) 7)))\
    (assert (distinct (f 0) (f 1)))\
    (assert (distinct (f 0) (f 2)))\
    (assert (distinct (f 1) (f 2)))\
    (assert (distinct (f 99) (f 100)))";

#[test]
fn a_checked_clique_after_many_satisfiable_starts_is_not_skipped() {
    let mut source = TRIANGLE.to_owned();
    for star in 0..41 {
        let center = 1000 + star * 4;
        for vertex in center..center + 4 {
            source.push_str(&format!(
                "(assert (or (= (f {vertex}) 3) (= (f {vertex}) 7)))"
            ));
        }
        for leaf in center + 1..center + 4 {
            source.push_str(&format!("(assert (distinct (f {center}) (f {leaf})))"));
        }
    }
    let script = read_script(&source);
    let control = control();
    let positions = seed::select(&script, &control)
        .unwrap()
        .expect("a conflicting clique");
    let receipt = NativeRefutation::check_seed(&script, &positions, &control)
        .unwrap()
        .expect("a checked refutation");
    assert!(receipt.current(&control));
}

#[test]
fn a_clique_seed_keeps_original_domains_and_occurrence_positions() {
    let script = read_script(TRIANGLE);
    let original_roots = script.roots.clone();
    let original_nodes = script.arena.len();
    let control = control();
    let positions = seed::select(&script, &control).unwrap().unwrap();
    assert_eq!(positions, [1, 2, 3, 4, 5, 6]);
    let receipt = NativeRefutation::check_seed(&script, &positions, &control)
        .unwrap()
        .unwrap();
    assert!(receipt.current(&control));
    assert_eq!(receipt.support(), &[1, 2, 3, 4, 5, 6]);
    assert_eq!(script.roots, original_roots);
    assert_eq!(script.arena.len(), original_nodes);
    assert!(refute(&script, &control).unwrap().is_some());
}

#[test]
fn selected_equal_formulas_keep_the_selected_original_occurrence() {
    let script = read_script(
        "(declare-fun f (Int) Int)\
        (assert true)(assert (= (f 0) 0))(assert (= (f 0) 0))\
        (assert true)(assert (= (f 0) 1))",
    );
    assert_eq!(script.roots[1], script.roots[2]);
    let receipt = NativeRefutation::check_seed(&script, &[2, 4], &control())
        .unwrap()
        .unwrap();
    assert_eq!(receipt.support(), &[2, 4]);
}

#[test]
fn forced_singletons_keep_every_domain_and_disequality_source() {
    let script = read_script(
        "(declare-fun f (Int) Int)\
        (assert true)\
        (assert (= (f 0) (- 3)))\
        (assert (or (= (f 1) (- 3)) (= (f 1) 7)))\
        (assert (= (f 2) 7))\
        (assert (distinct (f 0) (f 1)))\
        (assert (distinct (f 1) (f 2)))",
    );
    let positions = seed::select(&script, &control()).unwrap().unwrap();
    assert_eq!(positions, [1, 2, 3, 4, 5]);
    let receipt = NativeRefutation::check_seed(&script, &positions, &control())
        .unwrap()
        .unwrap();
    assert_eq!(receipt.support(), &[1, 2, 3, 4, 5]);
}

#[test]
fn intersected_original_lists_keep_both_restrictions() {
    let script = read_script(
        "(declare-fun f (Int) Int)\
        (assert true)\
        (assert (or (= (f 0) 3) (= (f 0) 7)))\
        (assert (or (= (f 0) 11) (= (f 0) 13)))",
    );
    let positions = seed::select(&script, &control()).unwrap().unwrap();
    assert_eq!(positions, [1, 2]);
    let receipt = NativeRefutation::check_seed(&script, &positions, &control())
        .unwrap()
        .unwrap();
    assert_eq!(receipt.support(), &[1, 2]);
}

#[test]
fn a_missing_domain_and_a_satisfiable_selected_query_mint_no_receipt() {
    let script = read_script(TRIANGLE);
    assert!(
        NativeRefutation::check_seed(&script, &[1, 2, 4, 5, 6], &control())
            .unwrap()
            .is_none()
    );
    let unbounded = read_script(
        "(declare-fun f (Int) Int)\
        (assert (or (= (f 0) 0) (= (f 0) 1)))\
        (assert (distinct (f 1) (f 0)))\
        (assert (distinct (f 1) 0))(assert (distinct (f 1) 1))",
    );
    assert!(seed::select(&unbounded, &control()).unwrap().is_none());
    assert!(
        NativeRefutation::check_seed(&unbounded, &[0, 1, 2, 3], &control())
            .unwrap()
            .is_none()
    );
}

#[test]
fn invalid_original_seed_indices_and_unsupported_shapes_never_publish() {
    let script = read_script(TRIANGLE);
    for positions in [vec![script.roots.len()], vec![2, 1], vec![1, 1]] {
        assert!(NativeRefutation::check_seed(&script, &positions, &control()).is_err());
    }
    let unsupported = read_script(
        "(declare-fun f (Int) Int)\
        (assert (or (= (f 0) 0) (= (f 1) 1)))",
    );
    assert!(seed::select(&unsupported, &control()).unwrap().is_none());
    assert!(NativeRefutation::check_seed(&unsupported, &[0], &control())
        .unwrap()
        .is_none());
    assert!(refute(&unsupported, &control()).unwrap().is_none());
}

#[test]
fn stopped_seed_check_withholds_a_receipt() {
    let script = read_script(TRIANGLE);
    let token = CancellationToken::new();
    let control = Rc::new(CheckControl::new(&CheckLimits {
        timeout: None,
        cancellation: Some(token.clone()),
    }));
    token.cancel();
    assert!(seed::select(&script, &control).is_err());
    assert!(NativeRefutation::check_seed(&script, &[1, 2, 3, 4, 5, 6], &control).is_err());
}

#[test]
fn discovery_exhaustion_and_an_empty_selected_query_supply_no_receipt() {
    let script = read_script(TRIANGLE);
    assert!(seed::select_bounded(&script, &control(), 0)
        .unwrap()
        .is_none());
    assert!(NativeRefutation::check_seed(&script, &[], &control())
        .unwrap()
        .is_none());
}

#[test]
fn seed_discovery_handles_false_roots_and_reversed_numeral_pins() {
    for (source, expected) in [
        ("(assert true)(assert false)", vec![1]),
        (
            "(declare-fun f (Int) Int)(assert true)(assert (distinct (f 0) (f 0)))",
            vec![1],
        ),
        (
            "(declare-fun f (Int) Int)(assert true)(assert (= 3 (f 0)))(assert (not (= (f 0) 3)))",
            vec![1, 2],
        ),
        (
            "(declare-fun f (Int) Int)(assert true)(assert (and (= (f 0) 3) (= 7 (f 0))))",
            vec![1],
        ),
    ] {
        let script = read_script(source);
        let positions = seed::select(&script, &control()).unwrap().unwrap();
        assert_eq!(positions, expected);
        let receipt = NativeRefutation::check_seed(&script, &positions, &control())
            .unwrap()
            .unwrap();
        assert_eq!(receipt.support(), expected.as_slice());
    }
}

#[test]
fn signed_literal_values_and_function_arguments_reach_fresh_full_checking() {
    for source in [
        "(declare-fun f (Int) Int)(assert true)\
            (assert (= (f (- 3)) (- 7)))(assert (distinct (f (- 3)) (- 7)))",
        "(declare-fun f (Int) Int)(assert true)\
            (assert (= (- 7) (f (- 3))))(assert (not (= (f (- 3)) (- 7))))",
    ] {
        let script = read_script(source);
        assert!(admitted(&script, &control()).unwrap());
        let positions = seed::select(&script, &control()).unwrap().unwrap();
        assert_eq!(positions, [1, 2]);
        let receipt = NativeRefutation::check_seed(&script, &positions, &control())
            .unwrap()
            .unwrap();
        assert_eq!(receipt.support(), &[1, 2]);
        assert!(receipt.current(&control()));
    }
    let script = read_script(
        "(declare-fun f (Int) Int)\
        (assert (= (f (- 3)) (- 7)))(assert (= (f 3) 7))\
        (assert (distinct (- 3) (- 4)))",
    );
    assert!(admitted(&script, &control()).unwrap());
    assert!(seed::select(&script, &control()).unwrap().is_none());
    assert!(refute(&script, &control()).unwrap().is_none());
}

#[test]
fn signed_literal_admission_excludes_general_arithmetic_and_fractional_values() {
    for body in [
        "(assert (= (f 0) (- x)))",
        "(assert (= (f 0) (- 3 2)))",
        "(assert (= (f 0) (- (- 3))))",
        "(assert (= (f (+ 1 2)) 0))",
        "(assert (= (f 0) (div 3 2)))",
    ] {
        let script = read_script(&format!(
            "(declare-fun f (Int) Int)(declare-const x Int){body}"
        ));
        assert!(!admitted(&script, &control()).unwrap());
        assert!(seed::select(&script, &control()).unwrap().is_none());
        assert!(refute(&script, &control()).unwrap().is_none());
    }
    let mut script = read_script("(declare-fun f (Int) Int)(assert (= (f 0) 0))");
    let fraction = script
        .arena
        .intern(Node::Number(Rational::from((1, 2))), Sort::Int);
    let negative = script.arena.app("-", vec![fraction], Sort::Int);
    assert!(integer(&script, fraction).is_none());
    assert!(integer(&script, negative).is_none());
    assert!(!ground(&script, fraction));
    assert!(!ground(&script, negative));
    for literal in [fraction, negative] {
        let root = script.arena.equal(literal, fraction);
        script.roots = vec![root];
        assert!(!admitted(&script, &control()).unwrap());
        assert!(refute(&script, &control()).unwrap().is_none());
    }
}

#[test]
fn late_cancellation_during_selected_support_mapping_withholds_the_receipt() {
    use std::cell::Cell;
    use std::time::Duration;

    let script = read_script(TRIANGLE);
    let positions = seed::select(&script, &control()).unwrap().unwrap();
    assert!(positions.len() < script.roots.len());
    let run = |deadline: u64| {
        let calls = Rc::new(Cell::new(0_u64));
        let clock = calls.clone();
        let control = Rc::new(CheckControl::with_test_clock(
            &CheckLimits {
                timeout: Some(Duration::from_secs(deadline)),
                cancellation: None,
            },
            move || {
                let call = clock.get();
                clock.set(call + 1);
                Duration::from_secs(call)
            },
        ));
        let result = refute(&script, &control);
        (result, calls.get())
    };
    let (accepted, polls) = run(u64::MAX);
    let accepted = accepted.unwrap().unwrap();
    assert_eq!(accepted.support(), positions.as_slice());
    let mut final_guard_refusals = 0;
    for deadline in polls - (accepted.support().len() as u64 + 1)..polls {
        let (result, _) = run(deadline);
        match result {
            Err(reason) if reason == "missing current selected Full receipt" => {
                final_guard_refusals += 1;
            }
            Err(reason) => assert_eq!(reason, "stopped: TimedOut"),
            Ok(_) => panic!("late deadline {deadline} returned a native result"),
        }
    }
    assert_eq!(final_guard_refusals, 1);
}

#[test]
fn opposite_signed_values_remain_two_distinct_palette_entries() {
    let script = read_script(
        "(declare-fun f (Int) Int)(assert true)\
         (assert (or (= (f 0) (- 3)) (= (f 0) 3)))\
         (assert (or (= (f 1) (- 3)) (= (f 1) 3)))\
         (assert (distinct (f 0) (f 1)))",
    );
    assert!(admitted(&script, &control()).unwrap());
    assert!(seed::select(&script, &control()).unwrap().is_none());
    assert!(
        NativeRefutation::check_seed(&script, &[1, 2, 3], &control())
            .unwrap()
            .is_none()
    );
    assert!(refute(&script, &control()).unwrap().is_none());
}

/// `terms` pairwise distinct terms over `values` values: any `values + 1` of them conflict.
fn dense_graph(terms: usize, values: usize) -> Script {
    let mut source = String::from("(declare-fun f (Int) Int)");
    for term in 0..terms {
        source.push_str("(assert (or");
        for value in 0..values {
            source.push_str(&format!(" (= (f {term}) {value})"));
        }
        source.push_str("))");
    }
    for left in 0..terms {
        for right in left + 1..terms {
            source.push_str(&format!("(assert (distinct (f {left}) (f {right})))"));
        }
    }
    read_script(&source)
}

/// The seed is one conflicting clique, its domains and its edges, and the checked replay accepts it.
fn assert_dense_seed(script: &Script, values: usize, positions: &[usize]) {
    let control = control();
    assert_eq!(positions.len(), (values + 1) + (values + 1) * values / 2);
    let receipt = NativeRefutation::check_seed(script, positions, &control)
        .unwrap()
        .unwrap();
    assert!(receipt.current(&control));
    assert_eq!(receipt.support(), positions);
}

#[test]
fn a_dense_graph_retries_discovery_before_checked_replay() {
    use std::cell::Cell;
    use std::time::Duration;

    // Four values keep the pigeonhole replay short; ten take a minute at any number of terms.
    let script = dense_graph(40, 4);
    // Every unit of discovery work polls once, so the poll count tells which passes ran.
    let polled = |select: &dyn Fn(&CheckControl) -> Option<Vec<usize>>| {
        let polls = Rc::new(Cell::new(0_u64));
        let clock = polls.clone();
        let control = CheckControl::with_test_clock(
            &CheckLimits {
                timeout: Some(Duration::MAX),
                cancellation: None,
            },
            move || {
                clock.set(clock.get() + 1);
                Duration::ZERO
            },
        );
        (select(&control), polls.get())
    };
    let bounded = |work| polled(&|control| seed::select_bounded(&script, control, work).unwrap());
    let mut work = 1;
    while bounded(work * 2).0.is_none() {
        work *= 2;
    }
    let (first, first_polls) = bounded(work);
    let (second, second_polls) = bounded(work * 2);
    assert!(first.is_none());
    let (found, polls) = polled(&|control| seed::select_from(&script, control, work).unwrap());
    assert_eq!(found, second);
    assert_eq!(polls, first_polls + second_polls, "both passes ran");
    assert_dense_seed(&script, 4, &found.unwrap());
}

#[test]
#[ignore = "Weekly: a minute-long check of the default discovery budget and a ten-value replay."]
fn weekly_the_default_budget_finds_a_seed_in_a_dense_350_term_graph() {
    let script = dense_graph(350, 10);
    assert!(seed::select_bounded(&script, &control(), 1_000_000)
        .unwrap()
        .is_none());
    let positions = seed::select(&script, &control()).unwrap().unwrap();
    assert_dense_seed(&script, 10, &positions);
}
