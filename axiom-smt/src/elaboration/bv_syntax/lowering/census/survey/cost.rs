use super::*;

fn measure(path: &str) -> String {
    let control = CheckControl::new(&CheckLimits::default());
    census::start();
    census::phase("read");
    let mut file = std::fs::File::open(path).unwrap();
    let result =
        read(&mut file, &control, usize::MAX).and_then(|input| run(&input, &control, false));
    let counters = census::take();
    let result = format!("{result:?}");
    row(path, &result, &counters)
}

fn row(path: &str, result: &str, counters: &census::Counters) -> String {
    let phases = counters
        .phase_ns
        .iter()
        .map(|(name, elapsed)| format!("{name:?}:{elapsed}"))
        .collect::<Vec<_>>()
        .join(",");
    format!(
        "{{\"path\":{path:?},\"result\":{result:?},\"nodes\":{},\"gates\":{},\"variables\":{},\"clauses\":{},\"operations\":{},\"wide_operations\":{},\"phase\":{:?},\"phase_ns\":{{{phases}}}}}",
        counters.aig_nodes,
        counters.gates,
        counters.variables,
        counters.clauses,
        counters.operations,
        counters.wide_operations,
        counters.phase,
    )
}

#[test]
fn rows_preserve_every_recorded_field_and_error() {
    census::start();
    census::update(|counters| {
        counters.aig_nodes = 17;
        counters.gates = 19;
        counters.variables = 23;
        counters.clauses = 29;
        counters.operations = 31;
        counters.wide_operations = 37;
        counters.phase = "stopped";
        counters.phase_ns.insert("read", 41);
    });
    let counters = census::take();
    let output = row("input.smt2", "Err(Stopped(TimedOut))", &counters);
    for field in [
        "\"path\":\"input.smt2\"",
        "\"result\":\"Err(Stopped(TimedOut))\"",
        "\"nodes\":17",
        "\"gates\":19",
        "\"variables\":23",
        "\"clauses\":29",
        "\"operations\":31",
        "\"wide_operations\":37",
        "\"phase\":\"stopped\"",
        "\"phase_ns\":{\"read\":41}",
    ] {
        assert!(output.contains(field), "missing {field}: {output}");
    }
}

#[test]
fn measurement_rows_preserve_source_errors() {
    let path = std::env::temp_dir().join(format!("circuit-cost-error-{}.smt2", std::process::id()));
    std::fs::write(&path, "(assert undefined)").unwrap();
    let output = measure(path.to_str().unwrap());
    std::fs::remove_file(path).unwrap();
    assert!(output.contains("\"result\":\"Err("), "{output}");
    assert!(output.contains("\"operations\":0"), "{output}");
}

#[test]
fn answer_rows_include_the_original_model_check() {
    let directory = std::env::temp_dir().join(format!("original-model-row-{}", std::process::id()));
    std::fs::create_dir_all(&directory).unwrap();
    let input = directory.join("input.smt2");
    let paths = directory.join("paths");
    let output = directory.join("answers");
    let diagnostics = directory.join("diagnostics");
    std::fs::write(&input, "(declare-const x Bool)(assert x)(check-sat)").unwrap();
    std::fs::write(&paths, format!("{}\n", input.display())).unwrap();
    for (name, value) in [
        ("BV_LOWER_PATHS", paths.as_os_str()),
        ("BV_LOWER_OUTPUT", output.as_os_str()),
        ("BV_LOWER_DIAGNOSTICS", diagnostics.as_os_str()),
        ("BV_LOWER_MILLISECONDS", std::ffi::OsStr::new("1000")),
    ] {
        std::env::set_var(name, value);
    }
    super::super::whole_files();
    for name in [
        "BV_LOWER_PATHS",
        "BV_LOWER_OUTPUT",
        "BV_LOWER_DIAGNOSTICS",
        "BV_LOWER_MILLISECONDS",
    ] {
        std::env::remove_var(name);
    }
    let answer = std::fs::read_to_string(output).unwrap();
    let diagnostic = std::fs::read_to_string(diagnostics).unwrap();
    std::fs::remove_dir_all(directory).unwrap();
    assert!(answer.contains("\tsat\t"), "{answer}");
    assert!(
        diagnostic.contains("\"original_model_check\":\"accepted\""),
        "{diagnostic}"
    );
}

#[test]
#[ignore]
fn whole_files() {
    let paths = std::env::var("BV_COST_PATHS").unwrap();
    let output = std::env::var("BV_COST_OUTPUT").unwrap();
    let mut output = std::fs::File::create(output).unwrap();
    for path in std::fs::read_to_string(paths).unwrap().lines() {
        writeln!(output, "{}", measure(path)).unwrap();
        output.flush().unwrap();
    }
}

#[test]
fn counts_include_every_compiled_operation() {
    let control = CheckControl::new(&CheckLimits::default());
    let script = "(declare-const x (_ BitVec 8))(assert (= (bvadd x #x01) #x02))";
    let input = read(&mut script.as_bytes(), &control, usize::MAX).unwrap();
    census::start();
    run(&input, &control, false).unwrap();
    let counters = census::take();
    assert_eq!(counters.operations, 2);
    assert_eq!(counters.wide_operations, 2);
    assert_eq!(counters.phase, "first_check_complete");
    assert!(counters.phase_ns["first_check_operations_and_insertion"] > 0);
}

#[test]
fn cost_rows_record_the_completed_check() {
    let directory = std::env::temp_dir().join(format!("circuit-cost-{}", std::process::id()));
    std::fs::create_dir_all(&directory).unwrap();
    let input = directory.join("input.smt2");
    let paths = directory.join("paths");
    let output = directory.join("rows");
    std::fs::write(&input, "(declare-const x Bool)(assert x)").unwrap();
    std::fs::write(&paths, format!("{}\n", input.display())).unwrap();
    std::env::set_var("BV_COST_PATHS", &paths);
    std::env::set_var("BV_COST_OUTPUT", &output);
    whole_files();
    std::env::remove_var("BV_COST_PATHS");
    std::env::remove_var("BV_COST_OUTPUT");
    let rows = std::fs::read_to_string(output).unwrap();
    assert_eq!(rows.lines().count(), 1);
    assert!(rows.contains("\"first_check_complete\""));
    assert!(rows.contains("\"operations\":0"));
    assert!(rows.contains("\"phase_ns\":{"));
    std::fs::remove_dir_all(directory).unwrap();
}

#[test]
fn original_model_checks_keep_every_guard_outcome() {
    use crate::engine::bv_compose::{Candidate, DecodedNode};
    let active = CheckControl::new(&CheckLimits::default());
    let script = "(declare-const x Bool)(assert x)";
    let input = read(&mut script.as_bytes(), &active, usize::MAX).unwrap();
    let (_, _, problem) = source_problem(&input, &active, usize::MAX).unwrap();
    let mut candidate = Candidate {
        nodes: problem
            .nodes()
            .iter()
            .map(|node| DecodedNode {
                source: node.id,
                width: None,
                bits: vec![true],
            })
            .collect(),
    };
    census::start();
    problem.census_model_guard(&candidate, &active).unwrap();
    assert_eq!(census::take().original_model_check, "accepted");
    candidate.nodes[0].bits[0] = false;
    census::start();
    assert!(matches!(
        problem.census_model_guard(&candidate, &active),
        Err(ComposeError::IncompleteSolver)
    ));
    assert_eq!(census::take().original_model_check, "rejected");
    let expired = CheckControl::new(&CheckLimits {
        timeout: Some(Duration::ZERO),
        ..CheckLimits::default()
    });
    census::start();
    assert!(matches!(
        problem.census_model_guard(&candidate, &expired),
        Err(ComposeError::Stopped(
            crate::check_control::StopReason::TimedOut
        ))
    ));
    assert_eq!(census::take().original_model_check, "stopped");
}

#[test]
fn census_model_check_stops_before_serialization() {
    let active = CheckControl::new(&CheckLimits::default());
    let input = read(
        &mut "(declare-const x Bool)(assert x)".as_bytes(),
        &active,
        usize::MAX,
    )
    .unwrap();
    let expired = CheckControl::with_test_clock(
        &CheckLimits {
            timeout: Some(Duration::from_nanos(1)),
            ..CheckLimits::default()
        },
        || {
            let mut checking = false;
            census::update(|counters| checking = counters.phase == "original_model_check");
            if checking {
                Duration::from_secs(1)
            } else {
                Duration::ZERO
            }
        },
    );
    census::start();
    let result = super::super::answer_recorded(&input, &expired, usize::MAX);
    assert!(matches!(
        result,
        Err(PipeFailure::Stopped(
            crate::check_control::StopReason::TimedOut
        ))
    ));
    assert_eq!(census::take().original_model_check, "stopped");
}
