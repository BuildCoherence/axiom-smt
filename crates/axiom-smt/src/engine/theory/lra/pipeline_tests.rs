#![cfg(test)]

use super::*;
use std::path::Path;

fn run(line: &str) -> Run {
    let problem = crate::engine::lra::atoms::loop_tests::parse_problem(line);
    let input = super::super::tests::node_input(&problem);
    let control = Rc::new(CheckControl::new(&crate::query::CheckLimits {
        timeout: Some(std::time::Duration::from_secs(110)),
        cancellation: None,
    }));
    let result = check_terms(&problem, input, control, 100_000).unwrap();
    assert!(
        result.reason.is_none(),
        "{}: {:?}",
        problem.identity,
        result.reason
    );
    assert_eq!(result.raw, problem.expected, "{}", problem.identity);
    assert_eq!(result.answer.logical_status(), Some(problem.expected));
    if result.raw == SolveResult::Sat {
        assert!(result.sat_originals, "{}", problem.identity);
        let Answer::CheckedSat(model) = &result.answer else {
            panic!("SAT must be independently checked")
        };
        assert_eq!(
            model.symbol_values.len(),
            usize::try_from(problem.variables).unwrap()
        );
    } else {
        assert_eq!(result.unsat_level, Some(UnsatEvidenceLevel::Lemma));
        assert!(matches!(
            result.answer,
            Answer::CheckedUnsat {
                level: UnsatEvidenceLevel::Lemma
            }
        ));
    }
    assert_eq!(result.stats.rejected, 0);
    assert_eq!(
        result.stats.recorded,
        result.stats.conflicts + result.stats.splits
    );
    assert_eq!(result.legacy_refused, 0);
    assert_eq!(result.stats.unique_conflicts, result.costs[2]);
    assert_eq!(result.stats.unique_splits, result.costs[3]);
    result
}

#[test]
fn checked_exact_real_model_accepts_originals() {
    let result = run("exact\tconjunctions\t2\tE:1,0:0:0,0:1/3;E:0,1:0:0,0:0\ta,0;a,1\t0,1\tsat");
    assert!(result.sat_originals);
    assert!(result.stats.recipes >= 4);
}

#[test]
fn checked_conflict_has_certifier_owned_acceptance() {
    let _switch = crate::engine::recompute_switch::set_off_for_test(false);
    let result = run("conflict\tconjunctions\t2\tL:1,0:0:0,0:0;G:1,0:0:0,0:1\ta,0;a,1\t0,1\tunsat");
    assert_eq!(result.costs[2], 1);
    assert!(result.stats.conflicts >= 1);
    assert_eq!(result.legacy_accepted, 1);
}

#[test]
fn checked_strict_touching_bounds_are_unsat() {
    run("strict\tstrict_chains\t2\tl:1,0:0:0,0:0;G:1,0:0:0,0:0\ta,0;a,1\t0,1\tunsat");
}

#[test]
fn checked_non_strict_touching_bounds_are_sat() {
    run("touch\tstrict_chains\t2\tL:1,0:0:0,0:0;G:1,0:0:0,0:0\ta,0;a,1\t0,1\tsat");
}

#[test]
fn checked_delta_interval_accepts_originals() {
    run("delta\tstrict_chains\t2\tg:1,0:0:0,0:0;l:1,0:0:0,0:1/2\ta,0;a,1\t0,1\tsat");
}

#[test]
fn checked_disequality_split_is_structural() {
    let result = run("split\tequalities\t2\tD:1,0:0:0,0:0;E:0,1:0:0,0:0\ta,0;a,1\t0,1\tsat");
    assert!(result.stats.splits >= 1);
}

#[test]
fn checked_constant_false_conflict_is_owned() {
    let result = run("constant\tconjunctions\t2\tL:0,0:1:0,0:0;L:1,0:0:0,0:0\ta,0;a,1\t0,1\tunsat");
    assert!(result.stats.conflicts >= 1);
}

#[test]
fn checked_boolean_unsat_needs_no_theory_conflict() {
    let result = run("boolean\tboolean\t2\tL:1,0:0:0,0:0\ta,0;n,0\t0,1\tunsat");
    assert_eq!(result.costs[2], 0);
    assert_eq!(result.stats.conflicts, 0);
    assert_eq!(result.unsat_level, Some(UnsatEvidenceLevel::Lemma));
}

#[test]
fn checked_multivariable_conflict_authenticates_rows() {
    run("rows\tconjunctions\t2\tL:1,0:0:0,0:0;L:0,1:0:0,0:0;G:1,1:0:0,0:1\ta,0;a,1;a,2\t0,1,2\tunsat");
}

#[test]
fn checked_boolean_alternative_keeps_original_assertions() {
    run("branch\tboolean\t2\tL:1,0:0:0,0:0;G:1,0:0:0,0:1;L:1,0:0:0,0:2\ta,0;a,1;a,2;&,0,1;&,1,2;|,3,4\t5,5\tsat");
}

#[test]
fn checked_generated_terms_accept_originals_and_lemma_conflicts() {
    let _switch = crate::engine::recompute_switch::set_off_for_test(false);
    let path =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/lra/generated-problems.tsv");
    let fixture = std::fs::read_to_string(path).unwrap();
    use std::io::Write;
    let mut records =
        std::env::var_os("REAL_CHECKED_CASES").map(|path| std::fs::File::create(path).unwrap());
    if let Some(records) = &mut records {
        writeln!(records, "identity\texpected\tanswer\tsat_originals\tunsat_level\temitted_conflicts\tcertifier_conflict_checks\tsplits\tbound_recipes\tboolean_steps\treordered\telapsed_ns\tcheck_deadline_s").unwrap();
    }
    let mut problems = 0;
    let mut sat = 0;
    let mut unsat = 0;
    let mut conflicts = 0;
    let mut splits = 0;
    let mut reordered = 0;
    let mut recipes = 0;
    let mut boolean_steps = 0;
    let mut legacy_accepted = 0;
    let mut legacy_refused = 0;
    let mut costs = [0usize; 4];
    for line in fixture.lines().skip(2) {
        let started = std::time::Instant::now();
        let result = run(line);
        if let Some(records) = &mut records {
            let identity = line.split('\t').next().unwrap();
            let answer = if result.raw == SolveResult::Sat {
                "CheckedSat"
            } else {
                "CheckedUnsat(Lemma)"
            };
            writeln!(
                records,
                "{identity}\t{:?}\t{answer}\t{}\t{:?}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t110",
                result.raw,
                result.sat_originals,
                result.unsat_level,
                result.costs[2],
                result.stats.conflicts,
                result.stats.splits,
                result.stats.recipes,
                result.stats.boolean_steps,
                result.stats.reordered,
                started.elapsed().as_nanos()
            )
            .unwrap();
        }
        problems += 1;
        if result.raw == SolveResult::Sat {
            sat += 1;
        } else {
            unsat += 1;
        }
        conflicts += result.stats.conflicts;
        splits += result.stats.splits;
        reordered += result.stats.reordered;
        recipes += result.stats.recipes;
        boolean_steps += result.stats.boolean_steps;
        legacy_accepted += result.legacy_accepted;
        legacy_refused += result.legacy_refused;
        for (total, count) in costs.iter_mut().zip(result.costs) {
            *total += count;
        }
        assert!(result.stats.conflicts >= result.costs[2]);
        assert!(result.stats.splits >= result.costs[3]);
    }
    assert_eq!((problems, sat, unsat), (5000, 2504, 2496));
    assert_eq!(
        costs,
        [
            23875,
            if cfg!(feature = "certify") {
                43010
            } else {
                43015
            },
            4745,
            1605
        ]
    );
    assert_eq!((legacy_accepted, legacy_refused), (4745, 0));
    println!("checked_native problems={problems} sat_originals={sat} unsat_lemma={unsat} conflicts_accepted={conflicts} emitted_conflicts={} legacy_accepted={legacy_accepted} legacy_refused={legacy_refused} splits_accepted={splits} emitted_splits={} bound_recipes={recipes} boolean_steps={boolean_steps} reordered_records={reordered}", costs[2], costs[3]);
}

#[test]
fn checked_pivot_exhaustion_withholds_a_logical_answer() {
    let problem = crate::engine::lra::atoms::loop_tests::parse_problem(
        "budget\tconjunctions\t2\tG:1,1:0:0,0:1\ta,0\t0,0\tsat",
    );
    for budget in [0, 1] {
        let input = super::super::tests::node_input(&problem);
        let result = check_terms(&problem, input, super::super::tests::control(), budget).unwrap();
        assert_eq!(result.raw, SolveResult::Unknown);
        assert!(result.answer.logical_status().is_none());
        assert!(
            matches!(result.answer, Answer::Incomplete(IncompleteReason::Search(SolveUnknown::Incomplete(HubIncompleteReason { kind: IncompleteKind::LraPivotBudget { pivot_budget }, .. }))) if pivot_budget == budget)
        );
        assert!(!result.sat_originals);
        assert!(result.unsat_level.is_none());
    }
}

#[test]
fn checked_first_middle_and_last_poll_withhold_an_answer() {
    use crate::query::CheckLimits;
    use std::cell::Cell;
    use std::time::Duration;
    let problem = crate::engine::lra::atoms::loop_tests::parse_problem("polls\tconjunctions\t2\tG:1,1:0:0,0:1;G:1,0:0:0,0:0;G:0,1:0:0,0:0\ta,0;a,1;a,2\t0,1,2\tsat");
    let run = |stop: usize| {
        let input = super::super::tests::node_input(&problem);
        let polls = Rc::new(Cell::new(0usize));
        let clock = polls.clone();
        let control = Rc::new(CheckControl::with_test_clock(
            &CheckLimits {
                timeout: Some(Duration::from_secs(1)),
                cancellation: None,
            },
            move || {
                let next = clock.get() + 1;
                clock.set(next);
                if next >= stop {
                    Duration::from_secs(1)
                } else {
                    Duration::ZERO
                }
            },
        ));
        let result = check_terms(&problem, input, control, 100_000);
        (result, polls.get())
    };
    let (result, polls) = run(usize::MAX);
    assert_eq!(
        result.unwrap().answer.logical_status(),
        Some(SolveResult::Sat)
    );
    assert!(polls > 3);
    for stop in [1, polls.div_ceil(2), polls] {
        let (result, observed) = run(stop);
        assert_eq!(observed, stop);
        match result {
            Err(Failure::Original(OriginalError::Stopped(StopReason::TimedOut)))
            | Err(Failure::Arithmetic(RealArithmeticRefusal::Stopped(StopReason::TimedOut))) => (),
            Ok(result) => assert!(
                matches!(result.answer, Answer::Stopped(StopReason::TimedOut)),
                "{result:?}"
            ),
            other => panic!("stop must stay typed: {other:?}"),
        }
    }
}

#[test]
fn checked_empty_assertions_include_unused_real_constants() {
    let problem = crate::engine::lra::atoms::loop_tests::Problem {
        identity: "empty".to_owned(),
        group: "conjunctions".to_owned(),
        variables: 2,
        atoms: Vec::new(),
        nodes: Vec::new(),
        assertions: Vec::new(),
        expected: SolveResult::Sat,
    };
    let input = super::super::tests::node_input(&problem);
    let result = check_terms(&problem, input, super::super::tests::control(), 100_000).unwrap();
    assert_eq!(result.answer.logical_status(), Some(SolveResult::Sat));
    let Answer::CheckedSat(model) = result.answer else {
        panic!("empty roots must yield checked SAT")
    };
    assert_eq!(model.symbols.len(), 2);
    assert!(model.symbol_values.iter().all(Option::is_some));
    assert_eq!(result.stats.conflicts, 0);
    assert_eq!(result.stats.boolean_steps, 0);
}

#[test]
fn checked_decimal_addition_keeps_the_original_operands() {
    let problem = crate::engine::lra::atoms::loop_tests::parse_problem(
        "decimal\tconjunctions\t2\tE:0,0:3/10:0,0:3/10\ta,0\t0,0\tsat",
    );
    let mut input = Rc::try_unwrap(super::super::tests::node_input(&problem))
        .ok()
        .unwrap();
    let (node, atom, kind) = {
        let mut arena = input.arena.borrow_mut();
        let a = arena
            .intern_real_constant(input.real, ExactRational::parse("1/10").unwrap())
            .unwrap();
        let b = arena
            .intern_real_constant(input.real, ExactRational::parse("1/5").unwrap())
            .unwrap();
        let sum = arena.intern_real_add(&[a, b]).unwrap();
        let right = arena
            .intern_real_constant(input.real, ExactRational::parse("3/10").unwrap())
            .unwrap();
        let node = arena.intern_real_equal(sum, right).unwrap();
        let atom = arena.intern_equality_atom(sum, right).unwrap();
        arena
            .freeze_real_problem(&[node])
            .unwrap()
            .check_arena(&arena)
            .unwrap();
        (node, atom, arena.atom(atom).unwrap())
    };
    input.atoms[0] = (atom, kind);
    input.boolean_nodes[0] = node;
    let result = check_terms(
        &problem,
        Rc::new(input),
        super::super::tests::control(),
        100_000,
    )
    .unwrap();
    assert_eq!(
        result.answer.logical_status(),
        Some(SolveResult::Sat),
        "{result:?}"
    );
    assert!(result.sat_originals);
}

#[test]
fn checked_two_hundred_digit_rational_is_exact() {
    let value = format!("{}7/97", "1".repeat(199));
    let line = format!("large\tconjunctions\t2\tE:1,0:0:0,0:{value}\ta,0\t0,0\tsat");
    assert!(run(&line).sat_originals);
}

#[test]
fn checked_difference_negative_cycle_uses_general_simplex() {
    let result =
        run("difference\tstrict_chains\t2\tL:1,-1:0:0,0:-1;L:-1,1:0:0,0:-1\ta,0;a,1\t0,1\tunsat");
    assert!(result.stats.conflicts >= 1);
}

#[test]
fn checked_every_boolean_alternative_is_inconsistent() {
    let result = run("alternatives\tboolean\t2\tL:1,0:0:0,0:0;G:1,0:0:0,0:1;L:0,1:0:0,0:0;G:0,1:0:0,0:1\ta,0;a,1;a,2;a,3;&,0,1;&,2,3;|,4,5\t6,6\tunsat");
    assert!(result.stats.conflicts >= 2);
}

#[test]
fn checked_false_equality_checks_the_strict_split_clause() {
    let result = run("strict_branches\tequalities\t2\tD:1,0:0:0,0:0;L:1,0:0:0,0:0;G:1,0:0:0,0:0\ta,0;a,1;a,2\t0,1,2\tunsat");
    assert!(result.stats.splits >= 1);
    assert_eq!(result.stats.unique_conflicts, 0);
}

#[test]
fn checked_negated_distinct_is_an_exact_equality() {
    let result = run("negated_distinct\tequalities\t2\tD:1,0:0:0,0:0\ta,0;n,0\t1,1\tsat");
    assert!(result.sat_originals);
    assert_eq!(result.stats.splits, 0);
    assert_eq!(result.stats.conflicts, 0);
}

/// The independent Farkas recheck of a certified conflict runs unless the
/// test-recompute switch is set; the checked answer is the same either way.
#[test]
fn the_farkas_recheck_follows_the_recompute_switch() {
    let line = "conflict\tconjunctions\t2\tL:1,0:0:0,0:0;G:1,0:0:0,0:1\ta,0;a,1\t0,1\tunsat";
    for off in [false, true] {
        let _switch = crate::engine::recompute_switch::set_off_for_test(off);
        let before = crate::engine::recompute_switch::farkas_rechecks();
        let result = run(line);
        let rechecks = crate::engine::recompute_switch::farkas_rechecks() - before;
        assert_eq!(result.costs[2], 1);
        assert_eq!(
            (rechecks, result.legacy_accepted),
            if off { (0, 0) } else { (1, 1) },
            "switch off {off}"
        );
    }
}
