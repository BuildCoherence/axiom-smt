use super::*;
use std::backtrace::Backtrace;
use std::cell::{Cell, RefCell};
use std::rc::Rc;
use std::time::Instant;

fn control(limit: Duration, trace: Rc<RefCell<Option<Backtrace>>>) -> CheckControl {
    let started = Instant::now();
    let remaining = Cell::new(0u8);
    let elapsed = Cell::new(Duration::ZERO);
    CheckControl::with_test_clock(
        &CheckLimits {
            timeout: Some(limit),
            ..CheckLimits::default()
        },
        move || {
            if remaining.get() == 0 {
                remaining.set(7);
                elapsed.set(started.elapsed());
                if elapsed.get() >= limit {
                    *trace.borrow_mut() = Some(Backtrace::force_capture());
                }
            } else {
                remaining.set(remaining.get() - 1);
            }
            elapsed.get()
        },
    )
}

fn run(input: &Input, control: &CheckControl, graph: bool) -> Result<String, PipeFailure> {
    census::phase("source");
    let (arena, _, problem) = source_problem(input, control, usize::MAX)?;
    census::phase("preprocess");
    let Some(problem) = problem
        .survey_preprocess(control)
        .map_err(|error| compose_error(error, &arena))?
    else {
        return Ok("{\"preprocess_contradiction\":true}".into());
    };
    if graph {
        census::survey::graph(&problem, &requested_budget(), 10_000_000, control)
            .map_err(|error| compose_error(error, &arena))
    } else {
        census::survey::first_check(&problem, &requested_budget(), control)
            .map_err(|error| compose_error(error, &arena))?;
        Ok("{\"first_check_complete\":true}".into())
    }
}

#[test]
#[ignore]
fn whole_files() {
    let paths = std::env::var("BV_SURVEY_PATHS").unwrap();
    let output = std::env::var("BV_SURVEY_OUTPUT").unwrap();
    let graph = std::env::var("BV_SURVEY_MODE").unwrap() == "graph";
    let seconds = if graph { 60 } else { 10 };
    let mut output = std::fs::File::create(output).unwrap();
    for path in std::fs::read_to_string(paths).unwrap().lines() {
        let trace = Rc::new(RefCell::new(None));
        let limit = Duration::from_secs(seconds);
        let control = control(limit, Rc::clone(&trace));
        census::start();
        census::phase("read");
        let mut file = std::fs::File::open(path).unwrap();
        let result =
            read(&mut file, &control, usize::MAX).and_then(|input| run(&input, &control, graph));
        let counters = census::take();
        let (result, error) = match result {
            Ok(result) => (result, String::new()),
            Err(error) => ("null".into(), format!("{error:?}")),
        };
        let phases = counters
            .phase_ns
            .iter()
            .map(|(name, elapsed)| format!("{name:?}:{elapsed}"))
            .collect::<Vec<_>>()
            .join(",");
        let trace = trace
            .borrow()
            .as_ref()
            .map(ToString::to_string)
            .unwrap_or_default();
        writeln!(output,"{{\"path\":{path:?},\"result\":{result},\"error\":{error:?},\"phase\":{:?},\"phase_ns\":{{{phases}}},\"nodes\":{},\"gates\":{},\"variables\":{},\"clauses\":{},\"decisions\":{},\"conflicts\":{},\"trace\":{trace:?}}}",
            counters.phase,counters.aig_nodes,counters.gates,counters.variables,counters.clauses,counters.decisions,counters.conflicts).unwrap();
        output.flush().unwrap();
    }
}

#[test]
fn graph_survey_reports_the_complete_graph_without_search() {
    let control = CheckControl::new(&CheckLimits::default());
    let script = "(declare-const x Bool)(declare-const y Bool)(assert (xor x y))";
    let input = read(&mut script.as_bytes(), &control, usize::MAX).unwrap();
    census::start();
    let result = run(&input, &control, true).unwrap();
    let counters = census::take();
    assert!(result.contains("\"complete\":true"));
    assert!(result.contains("\"nodes\":7"));
    assert_eq!(counters.decisions, 0);
    assert_eq!(counters.conflicts, 0);
    assert!(counters.phase_ns.contains_key("aig_build"));
    assert!(counters.phase_ns.contains_key("graph_analysis"));
    assert!(counters.phase_ns.values().all(|&duration| duration > 0));
}

#[test]
fn survey_clock_captures_the_first_stop() {
    let trace = Rc::new(RefCell::new(None));
    let active = control(Duration::MAX, Rc::clone(&trace));
    for _ in 0..16 {
        assert!(active.poll().is_ok());
    }
    assert!(trace.borrow().is_none());
    let expired = control(Duration::ZERO, Rc::clone(&trace));
    assert_eq!(
        expired.poll(),
        Err(crate::check_control::StopReason::TimedOut)
    );
    assert!(trace.borrow().is_some());
}

#[test]
fn first_check_survey_does_not_enter_search() {
    let control = CheckControl::new(&CheckLimits::default());
    let script = "(declare-const x Bool)(declare-const y Bool)(assert (xor x y))";
    let input = read(&mut script.as_bytes(), &control, usize::MAX).unwrap();
    census::start();
    assert_eq!(
        run(&input, &control, false).unwrap(),
        "{\"first_check_complete\":true}"
    );
    let counters = census::take();
    assert_eq!(counters.phase, "first_check_complete");
    assert_eq!(counters.decisions, 0);
    assert_eq!(counters.conflicts, 0);
    assert!(!counters.phase_ns.contains_key("search"));
    assert!(counters.phase_ns.contains_key("first_check_gate"));
    assert!(counters.phase_ns.contains_key("first_check_binding"));
    assert!(counters
        .phase_ns
        .contains_key("first_check_operations_and_insertion"));
}

#[path = "survey/cost.rs"]
mod cost;
