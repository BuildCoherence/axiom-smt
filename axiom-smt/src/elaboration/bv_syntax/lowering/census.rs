use super::*;
use crate::engine::bv_compose::census;

fn prepared_widths(input: &Input) -> (u32, u32) {
    let control = CheckControl::new(&CheckLimits::default());
    let usage = parameter_usage(input, &control).unwrap();
    let mut graphs: Vec<_> = input.graphs.iter().collect();
    let mut definitions = HashSet::new();
    let mut largest = 0;
    let mut arithmetic = 0;
    while let Some(graph) = graphs.pop() {
        let mut pending = vec![graph.root];
        let mut visited = HashSet::new();
        while let Some(id) = pending.pop() {
            if !visited.insert(id) {
                continue;
            }
            match &graph.nodes[id].kind {
                Kind::Apply {
                    operator,
                    arguments,
                } => {
                    for &argument in arguments {
                        let width = match graph.nodes[argument].sort {
                            Sort::BitVector(width) => width.get(),
                            Sort::Bool | Sort::Array(_) | Sort::Uninterpreted(_) => 1,
                        };
                        largest = largest.max(width);
                        if matches!(
                            operator,
                            Operator::Multiply
                                | Operator::Udiv
                                | Operator::Urem
                                | Operator::Sdiv
                                | Operator::Srem
                                | Operator::Smod
                        ) {
                            arithmetic = arithmetic.max(width);
                        }
                        pending.push(argument);
                    }
                }
                Kind::Call {
                    definition,
                    arguments,
                } => {
                    for &parameter in &usage[*definition] {
                        pending.push(arguments[parameter]);
                    }
                    if definitions.insert(*definition) {
                        graphs.push(&input.environment.definitions[*definition].body);
                    }
                }
                Kind::Function { arguments, .. } => pending.extend(arguments.iter().copied()),
                _ => {}
            }
        }
    }
    (largest, arithmetic)
}

fn answer_recorded(
    input: &Input,
    control: &CheckControl,
    node_budget: usize,
) -> Result<(String, String, Metrics), PipeFailure> {
    let budget = requested_budget();
    let mut limits = ComposeLimits::for_budget(&budget);
    limits.max_nodes = limits.max_nodes.min(node_budget);
    census::phase("source");
    let (arena, lowered, problem) = source_problem(input, control, node_budget)?;
    census::widths(&problem);
    let (outcome, metrics) = problem
        .decide_with_census(&budget, &limits, control)
        .map_err(|error| compose_error(error, &arena))?;
    match outcome {
        BvOutcome::Satisfiable(candidate) => {
            census::phase("original_model_check");
            problem
                .census_model_guard(&candidate, control)
                .map_err(|error| compose_error(error, &arena))?;
            census::phase("serialization");
            Ok((
                "sat".into(),
                model_controlled(&candidate, &lowered, control)?,
                metrics,
            ))
        }
        BvOutcome::Unsatisfiable => Ok(("unsat".into(), String::new(), metrics)),
        BvOutcome::Unknown(reason) => {
            #[cfg(feature = "certify")]
            {
                Err(PipeFailure::Certificate {
                    reason: crate::engine::encode::bv_terminal::Reason::Stopped(reason),
                    metrics: Box::new(metrics),
                })
            }
            #[cfg(not(feature = "certify"))]
            Err(PipeFailure::Stopped(reason))
        }
        BvOutcome::CertificateUnknown(reason) => Err(PipeFailure::Certificate {
            reason,
            metrics: Box::new(metrics),
        }),
    }
}

#[test]
#[ignore]
fn whole_files() {
    let list = std::env::var("BV_LOWER_PATHS").expect("path list");
    let output_path = std::env::var("BV_LOWER_OUTPUT").expect("output path");
    let diagnostic_path = std::env::var("BV_LOWER_DIAGNOSTICS").expect("diagnostic path");
    let milliseconds = std::env::var("BV_LOWER_MILLISECONDS")
        .expect("milliseconds")
        .parse()
        .expect("integer milliseconds");
    let mut output = std::fs::File::create(output_path).unwrap();
    let mut diagnostics = std::fs::File::create(diagnostic_path).unwrap();
    for path in std::fs::read_to_string(list).unwrap().lines() {
        census::start();
        census::phase("read");
        let control = CheckControl::new(&CheckLimits {
            timeout: Some(Duration::from_millis(milliseconds)),
            ..CheckLimits::default()
        });
        let mut file = std::fs::File::open(path).unwrap();
        let (causes, result) = match read(&mut file, &control, usize::MAX) {
            Ok(input) => {
                census::phase("causes");
                let causes = reachable_causes(&input, &control)
                    .unwrap_or_default()
                    .into_iter()
                    .collect::<Vec<_>>()
                    .join(";");
                let result = answer_recorded(&input, &control, usize::MAX);
                let (operand_width, arithmetic_width) = prepared_widths(&input);
                census::update(|counters| {
                    counters.operand_width = Some(operand_width);
                    counters.arithmetic_width = Some(arithmetic_width);
                });
                (causes, result)
            }
            Err(error) => (String::new(), Err(error)),
        };
        let (state, model, reason) = match result {
            Ok((state, model, metrics)) => (state, model, format!("metrics={}", metrics.json())),
            Err(error) => (status(&error).into(), String::new(), detail(&error)),
        };
        let counters = census::take();
        let width = |value: Option<u32>| value.map_or("null".into(), |width| width.to_string());
        writeln!(diagnostics,
            "{{\"path\":{path:?},\"phase\":{:?},\"gates\":{},\"aig_nodes\":{},\"variables\":{},\"clauses\":{},\"decisions\":{},\"conflicts\":{},\"operand_width\":{},\"arithmetic_width\":{},\"original_model_check\":{:?}}}",
            counters.phase, counters.gates, counters.aig_nodes, counters.variables, counters.clauses,
            counters.decisions, counters.conflicts, width(counters.operand_width), width(counters.arithmetic_width), counters.original_model_check).unwrap();
        let model = model
            .replace('\t', "\\t")
            .replace('\n', "\\n")
            .replace('\r', "\\r");
        writeln!(
            output,
            "{path}\t{state}\t{causes}\t{model}\t{}",
            reason.replace(['\n', '\t'], " ")
        )
        .unwrap();
        output.flush().unwrap();
        diagnostics.flush().unwrap();
    }
}

fn fixture(script: &str, recorded: bool) -> (String, String, census::Counters) {
    let control = CheckControl::new(&CheckLimits::default());
    let input = read(&mut script.as_bytes(), &control, usize::MAX).unwrap();
    census::start();
    let result = if recorded {
        answer_recorded(&input, &control, usize::MAX)
    } else {
        answer_profiled(&input, &control, usize::MAX)
    };
    let counters = census::take();
    let (state, model, _) = result.unwrap();
    (state, model, counters)
}

#[test]
fn recorded_boolean_search_reports_the_built_graph_and_payload() {
    let script = "(declare-const x Bool)(declare-const y Bool)(assert (xor x y))";
    let (state, _, counters) = fixture(script, true);
    assert_eq!(state, "sat");
    assert_eq!(counters.gates, 5);
    assert_eq!(counters.aig_nodes, 7);
    assert_eq!(counters.variables, 5);
    assert_eq!(counters.clauses, 10);
    assert!(counters.decisions > 0);
    assert_eq!(counters.operand_width, Some(1));
    assert_eq!(counters.arithmetic_width, Some(0));
    assert_eq!(counters.phase, "serialization");
}

#[test]
fn recorded_unsatisfiable_search_keeps_conflicts_and_decisions() {
    let script = "(declare-const x Bool)(declare-const y Bool)(assert (and (or x y) (or x (not y)) (or (not x) y) (or (not x) (not y))))";
    let (state, _, counters) = fixture(script, true);
    assert_eq!(state, "unsat");
    assert!(counters.conflicts > 0);
    assert!(counters.decisions > 0);
    #[cfg(not(feature = "certify"))]
    assert_eq!(counters.phase, "search");
    #[cfg(feature = "certify")]
    {
        assert_eq!(counters.phase, "certificate");
        assert!(counters.phase_ns.get("search").is_some_and(|&ns| ns > 0));
        assert!(counters
            .phase_ns
            .get("certificate")
            .is_some_and(|&ns| ns > 0));
        assert_eq!(
            crate::engine::encode::certificate_census().final_conflicts,
            1
        );
    }
}

#[test]
fn recorded_widths_measure_operands_and_arithmetic_separately() {
    let script = "(declare-const x (_ BitVec 4))(declare-const y (_ BitVec 4))(assert (distinct (concat (bvmul x y) y) #b00000000))";
    let (state, _, counters) = fixture(script, true);
    assert_eq!(state, "sat");
    assert_eq!(counters.operand_width, Some(8));
    assert_eq!(counters.arithmetic_width, Some(4));
}

#[test]
fn recorded_preprocessing_preserves_answers_and_exact_models() {
    let operators = [
        "bvadd", "bvsub", "bvmul", "bvand", "bvor", "bvxor", "bvudiv", "bvurem", "bvsdiv",
        "bvsrem", "bvsmod", "bvshl", "bvlshr", "bvashr",
    ];
    for operator in operators {
        for value in [0, 1, 7, 15] {
            for asserted_definition in [false, true] {
                let definition = if asserted_definition {
                    "(assert (= x #b0001))"
                } else {
                    ""
                };
                let script = format!("(declare-const x (_ BitVec 4))(declare-const y (_ BitVec 4)){definition}(assert (distinct ({operator} x y) (_ bv{value} 4)))");
                let original = fixture(&script, false);
                let recorded = fixture(&script, true);
                assert_eq!(
                    (&recorded.0, &recorded.1),
                    (&original.0, &original.1),
                    "{script}"
                );
            }
        }
    }
}

#[test]
fn recorded_wide_preprocessing_preserves_answers_and_exact_models() {
    let script = "(declare-const x (_ BitVec 33))(declare-const y (_ BitVec 33))(assert (= (bvmul x y) (_ bv0 33)))";
    let original = fixture(script, false);
    let recorded = fixture(script, true);
    assert_eq!((&recorded.0, &recorded.1), (&original.0, &original.1));
    assert_eq!(recorded.2.arithmetic_width, Some(33));
}

#[test]
fn recorded_arithmetic_widths_include_each_division_and_remainder() {
    for operator in ["bvmul", "bvudiv", "bvurem", "bvsdiv", "bvsrem", "bvsmod"] {
        let script = format!("(declare-const x (_ BitVec 4))(declare-const y (_ BitVec 4))(assert (distinct ({operator} x y) (_ bv0 4)))");
        let (_, _, counters) = fixture(&script, true);
        assert_eq!(counters.arithmetic_width, Some(4), "{operator}");
        let control = CheckControl::new(&CheckLimits::default());
        let input = read(&mut script.as_bytes(), &control, usize::MAX).unwrap();
        assert_eq!(prepared_widths(&input), (4, 4), "{operator}");
    }
    let script = "(declare-const x Bool)(declare-const y Bool)(assert (xor x y))";
    let control = CheckControl::new(&CheckLimits::default());
    let input = read(&mut script.as_bytes(), &control, usize::MAX).unwrap();
    assert_eq!(prepared_widths(&input), (1, 0));
}

#[test]
fn recorded_preprocessing_keeps_folded_contradictions_and_reconstruction() {
    for script in [
        "(declare-const x (_ BitVec 4))(assert (= x #b0001))(assert (= x #b0010))",
        "(declare-const x (_ BitVec 4))(declare-const y (_ BitVec 4))(assert (= x (bvadd y #b0001)))(assert (= y #b0010))(assert (= x #b0011))",
    ] {
        let original = fixture(script, false);
        let recorded = fixture(script, true);
        assert_eq!((&recorded.0, &recorded.1), (&original.0, &original.1));
    }
}

#[test]
fn recorded_compile_guard_keeps_partial_gate_counts() {
    let script = "(declare-const x Bool)(declare-const y Bool)(assert (xor x y))";
    let control = CheckControl::new(&CheckLimits::default());
    let input = read(&mut script.as_bytes(), &control, usize::MAX).unwrap();
    let (_, _, problem) = source_problem(&input, &control, usize::MAX).unwrap();
    let mut limits = ComposeLimits::for_budget(&budget());
    limits.max_gates = 0;
    census::start();
    let result = census::decide(&problem, &budget(), &limits, &control);
    assert!(matches!(
        result,
        Err(ComposeError::Lower(AigError::Exhausted { .. }))
    ));
    let counters = census::take();
    assert_eq!(counters.phase, "aig_build");
    assert_eq!(counters.aig_nodes, 1);
    assert_eq!(counters.gates, 0);
    assert_eq!(counters.variables, 0);
    assert_eq!(counters.clauses, 0);
}

#[test]
fn dormant_recording_does_not_keep_a_previous_graph() {
    census::start();
    census::update(|counters| counters.gates = 123);
    assert_eq!(census::take().gates, 123);
    let _ = fixture("(assert true)", true);
    census::update(|counters| counters.gates = 456);
    assert_eq!(census::take().gates, 0);
}

#[test]
fn recorded_compile_guard_keeps_nonzero_partial_gates() {
    let script = "(declare-const x Bool)(declare-const y Bool)(assert (xor x y))";
    let control = CheckControl::new(&CheckLimits::default());
    let input = read(&mut script.as_bytes(), &control, usize::MAX).unwrap();
    let (_, _, problem) = source_problem(&input, &control, usize::MAX).unwrap();
    let mut limits = ComposeLimits::for_budget(&budget());
    limits.max_gates = 3;
    census::start();
    let result = census::decide(&problem, &budget(), &limits, &control);
    assert!(matches!(
        result,
        Err(ComposeError::Lower(AigError::Exhausted { .. }))
    ));
    let counters = census::take();
    assert_eq!(counters.phase, "aig_build");
    assert_eq!(counters.aig_nodes, 7);
    assert_eq!(counters.gates, 5);
    assert_eq!(counters.variables, 0);
    assert_eq!(counters.clauses, 0);
}

#[test]
fn prepared_widths_include_refused_shapes_and_skip_unused_arguments() {
    for (script, expected) in [
        ("(declare-const x (_ BitVec 65))(declare-const y (_ BitVec 65))(assert (= (ite true (bvmul x y) x) y))", (65, 65)),
        ("(define-fun ignore ((x (_ BitVec 200))) Bool true)(declare-const unused (_ BitVec 200))(assert (ignore unused))", (0, 0)),
        ("(define-fun ignore ((x (_ BitVec 200))) Bool true)(declare-const unused (_ BitVec 200))(assert (ignore (bvmul unused unused)))", (0, 0)),
        ("(define-fun square ((x (_ BitVec 64))) (_ BitVec 64) (bvmul x x))(declare-const x (_ BitVec 64))(assert (= (square x) (square x)))", (64, 64)),
    ] {
        let control = CheckControl::new(&CheckLimits::default());
        let input = read(&mut script.as_bytes(), &control, usize::MAX).unwrap();
        assert_eq!(prepared_widths(&input), expected);
    }
}

#[path = "census/survey.rs"]
mod survey;
