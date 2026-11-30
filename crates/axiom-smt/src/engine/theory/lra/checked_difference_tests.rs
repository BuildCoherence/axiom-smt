use super::*;
use crate::engine::lra::atoms::loop_tests::parse_problem;
use crate::query::CheckLimits;

fn prepare_full(
    problem: &Problem,
    integer: bool,
    control: Rc<CheckControl>,
    pivot_budget: usize,
    binding: Rc<()>,
) -> (Prepared<Full>, Vec<(IrId, Lit)>) {
    let input = super::super::integer_join::input(problem, &control, integer, 128)
        .unwrap_or_else(|_| panic!("input"));
    let mut sources = input.boolean_nodes.clone();
    sources.extend(checked::source_nodes(&input, &control).unwrap());
    let assertions: Vec<_> = problem
        .assertions
        .iter()
        .map(|&at| input.boolean_nodes[at])
        .collect();
    let constants: Vec<_> = input
        .variables
        .iter()
        .enumerate()
        .map(|(at, &node)| DeclaredConstant {
            name: format!("x{at}"),
            node,
            sort: input.real,
        })
        .collect();
    let full_control = control.clone();
    let (prepared, encoded) = prepare_with_mode(
        Encoding::Problem(problem),
        input,
        &constants,
        OriginalRoots {
            assertions: &assertions,
            assumptions: &[],
            sources: &sources,
            lemmas: &[],
        },
        control,
        pivot_budget,
        move |context| Full::new(context, binding, full_control),
        runtime::Search::LeastFill(None),
        false,
    )
    .unwrap();
    (prepared, encoded.unwrap())
}

fn solve(line: &str, integer: bool) -> Run {
    let problem = parse_problem(line);
    let control = Rc::new(CheckControl::new(&CheckLimits::default()));
    let binding = Rc::new(());
    let (mut prepared, booleans) =
        prepare_full(&problem, integer, control.clone(), 1, binding.clone());
    let plugin = prepared
        .solver
        .theory_mut()
        .arithmetic_mut(super::super::ARITHMETIC);
    plugin.select_checked_difference(&control).unwrap();
    assert!(plugin.solver.uses_difference());
    if plugin.propagation.is_none() {
        plugin.enable_checked_bound_propagation();
    }
    let raw = prepared.solver.solve(&[], &mut || control.poll().is_err());
    let run = read_result(
        &mut prepared,
        Encoding::Problem(&problem),
        control.clone(),
        &booleans,
        raw,
        None,
        None,
        Phase::Solve,
        false,
    )
    .unwrap();
    assert_eq!(run.raw, problem.expected, "{line}: {run:?}");
    assert_eq!(run.costs[1], 0, "graph must not pivot");
    assert_eq!(run.stats.rejected, 0);
    if problem.expected == SolveResult::Sat {
        assert!(run.sat_originals);
        assert!(matches!(run.answer, Answer::CheckedSat(_)));
    } else {
        assert!(matches!(run.answer, Answer::FullUnsat { .. }));
        assert!(run.stats.accepted > 0);
        if let Answer::FullUnsat { receipt } = &run.answer {
            assert!(receipt.verifies(&binding, &control));
            assert_eq!(run.support.as_deref(), Some(receipt.support()));
        }
    }
    run
}

#[test]
fn default_full_difference_search_retains_simplex_and_original_support() {
    let problem = parse_problem(
        "default-full\tgraph\t3\tL:1,-1,0:0:0,0,0:2;L:0,1,-1:0:0,0,0:3;L:-1,0,1:0:0,0,0:-6\ta,0;a,1;a,2\t0,1,2\tunsat",
    );
    for integer in [false, true] {
        let control = Rc::new(CheckControl::new(&CheckLimits::default()));
        let binding = Rc::new(());
        let (mut prepared, booleans) =
            prepare_full(&problem, integer, control.clone(), 100_000, binding.clone());
        assert!(!prepared
            .solver
            .theory()
            .arithmetic(super::super::ARITHMETIC)
            .solver
            .uses_difference());
        let raw = prepared.solver.solve(&[], &mut || control.poll().is_err());
        assert!(!prepared
            .solver
            .theory()
            .arithmetic(super::super::ARITHMETIC)
            .solver
            .uses_difference());
        let run = read_result(
            &mut prepared,
            Encoding::Problem(&problem),
            control.clone(),
            &booleans,
            raw,
            None,
            None,
            Phase::Solve,
            true,
        )
        .unwrap();
        assert_eq!(run.raw, SolveResult::Unsat, "{run:?}");
        assert!(run.costs[1] > 0, "simplex must perform pivot work");
        assert_eq!(run.stats.rejected, 0);
        assert_eq!(run.unsat_level, Some(UnsatEvidenceLevel::Full));
        let Answer::FullUnsat { receipt } = &run.answer else {
            panic!("missing Full receipt: {run:?}");
        };
        assert!(receipt.verifies(&binding, &control));
        assert!(!receipt.verifies(&Rc::new(()), &control));
        assert_eq!(run.support.as_deref(), Some(receipt.support()));
        assert_eq!(run.support, Some(vec![0, 1, 2]));
    }
}

#[test]
fn checked_difference_cycles_preserve_strict_endpoints_and_scaled_rows() {
    for integer in [false, true] {
        for (relation, expected) in [("L", "sat"), ("l", "unsat")] {
            solve(&format!("cycle\tgraph\t3\tL:2,-2,0:0:0,0,0:4;L:0,1,-1:0:0,0,0:3;{relation}:-1,0,1:0:0,0,0:-5\ta,0;a,1;a,2\t0,1,2\t{expected}"), integer);
        }
    }
}

#[test]
fn checked_difference_models_anchor_zero_and_preserve_wide_rationals() {
    solve("anchor\tgraph\t2\tG:1,0:0:0,0:100000000000000000000000000000001/3;L:1,-1:0:0,0:-1/7;L:0,1:0:0,0:100000000000000000000000000000002/3\ta,0;a,1;a,2\t0,1,2\tsat", false);
}

#[test]
fn checked_difference_integer_gap_branches_on_the_difference_form() {
    for (upper, expected) in [(1, "unsat"), (2, "sat")] {
        solve(&format!("integer-gap\tgraph\t2\tL:1,-1:0:0,0:0;G:1,-1:0:0,0:{upper}\ta,0;a,1;n,0;n,1\t2,3\t{expected}"), true);
    }
}

#[test]
fn checked_difference_disequality_and_alternative_cycles_backtrack() {
    for integer in [false, true] {
        solve("choices\tgraph\t3\tE:1,-1,0:0:0,0,0:0;L:0,1,-1:0:0,0,0:0;L:-1,0,1:0:0,0,0:-1;G:-1,0,1:0:0,0,0:1\ta,0;a,1;a,2;a,3;n,0;|,2,3\t1,4,5\tsat", integer);
    }
}

#[test]
fn checked_difference_random_cycles_match_integer_bellman_ford() {
    let mut seed = 0x5ab1_u64;
    for case in 0..32 {
        let mut edges = Vec::new();
        let mut atoms = Vec::new();
        for edge in 0..12 {
            seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1);
            let from = (seed >> 32) as usize % 4;
            let to = (from + 1 + edge % 3) % 4;
            let weight = if case % 2 == 0 {
                let potential = |node: usize| (node * (case + 1) % 7) as i64 - 3;
                potential(to) - potential(from) + (seed >> 40) as i64 % 4
            } else {
                (seed >> 40) as i64 % 9 - 4
            };
            edges.push((from, to, weight));
            let mut coefficients = [0; 4];
            coefficients[to] = 1;
            coefficients[from] = -1;
            atoms.push(format!(
                "L:{}:0:0,0,0,0:{weight}",
                coefficients.map(|v| v.to_string()).join(",")
            ));
        }
        let mut distance = [0; 4];
        let mut changed = false;
        for _ in 0..4 {
            changed = false;
            for &(from, to, weight) in &edges {
                if distance[to] > distance[from] + weight {
                    distance[to] = distance[from] + weight;
                    changed = true;
                }
            }
        }
        let expected = if changed { "unsat" } else { "sat" };
        let nodes = (0..atoms.len())
            .map(|i| format!("a,{i}"))
            .collect::<Vec<_>>()
            .join(";");
        let roots = (0..atoms.len())
            .map(|i| i.to_string())
            .collect::<Vec<_>>()
            .join(",");
        for integer in [false, true] {
            solve(
                &format!(
                    "random-{case}\tgraph\t4\t{}\t{nodes}\t{roots}\t{expected}",
                    atoms.join(";")
                ),
                integer,
            );
        }
    }
}

fn offset_domain_problem(size: usize, expected: &str) -> String {
    let variables = size + 1;
    let zero = vec!["0"; variables].join(",");
    let mut atoms = Vec::new();
    let mut atom = |a: usize, b: usize, relation: &str, value: i64| {
        let mut coefficients = vec![0; variables];
        coefficients[a] = 1;
        coefficients[b] = -1;
        let terms = coefficients
            .iter()
            .map(|value| value.to_string())
            .collect::<Vec<_>>()
            .join(",");
        atoms.push(format!("{relation}:{terms}:0:{zero}:{value}"));
    };
    for variable in 0..size {
        atom(variable, size, "G", 0);
        atom(variable, size, "L", i64::try_from(size - 1).unwrap());
    }
    for a in 0..size {
        for b in a + 1..size {
            let offset = i64::try_from(b - a).unwrap();
            for value in [0, offset, -offset] {
                atom(a, b, "D", value);
            }
        }
    }
    let mut nodes = (0..atoms.len())
        .map(|index| format!("a,{index}"))
        .collect::<Vec<_>>();
    let mut root = 0;
    for index in 1..atoms.len() {
        nodes.push(format!("&,{root},{index}"));
        root = nodes.len() - 1;
    }
    format!(
        "offset-domain\tgraph\t{variables}\t{}\t{}\t{root},{root}\t{expected}",
        atoms.join(";"),
        nodes.join(";")
    )
}

#[test]
fn checked_difference_repair_validates_originals_without_boolean_splits() {
    let run = solve(&offset_domain_problem(8, "sat"), true);
    assert_eq!(run.costs[3], 0);
    assert_eq!(run.stats.splits, 0);
}

#[test]
fn checked_difference_failed_repair_retains_full_unsat_split_evidence() {
    let run = solve(&offset_domain_problem(3, "unsat"), true);
    assert!(run.costs[3] > 0);
}
