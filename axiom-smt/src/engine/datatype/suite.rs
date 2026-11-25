use std::fs::File;
use std::io::{BufWriter, Write};
use std::path::Path;
use std::rc::Rc;
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};

use crate::check_control::CheckControl;
use crate::query::CheckLimits;

use super::solve_str_with_control;

fn sanitized(value: &str) -> String {
    value.replace(['\n', '\r', '\t'], " ")
}

fn recorded_status(source: &str) -> &str {
    source
        .split(":status")
        .nth(1)
        .and_then(|tail| tail.split_whitespace().next())
        .map(|word| word.trim_end_matches(')'))
        .filter(|word| matches!(*word, "sat" | "unsat"))
        .unwrap_or("unknown")
}

fn limit(name: &str, default: u64) -> u64 {
    std::env::var(name)
        .ok()
        .and_then(|text| text.parse().ok())
        .unwrap_or(default)
}

fn stopped(deadline: u64) -> bool {
    SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .expect("clock follows epoch")
        .as_secs()
        >= deadline
}

#[test]
#[ignore = "Reads an explicit corpus manifest and writes named outcome rows."]
fn library_rows() {
    let input = std::env::var("DATATYPE_CASE_LIST").expect("DATATYPE_CASE_LIST");
    let output = std::env::var("DATATYPE_ROWS").expect("DATATYPE_ROWS");
    assert!(Path::new(&input).is_absolute());
    assert!(Path::new(&output).is_absolute());
    let manifest = std::fs::read_to_string(&input).unwrap();
    let mut rows = BufWriter::new(File::create(&output).unwrap());
    writeln!(rows, "path\texpected\tstatus\tmodel_evaluated\tchecked_steps\tdatatype_steps\tdt_project\tdt_tester\tdt_constructor\tdt_cases\tdt_unique\tdt_disjoint\tdt_injective\tdt_cycle\teuf_steps\trup_steps\tseed_reintroductions\tassumption_reintroductions\tterminal_witness\trecords_consumed\tproof_receipt_available\tconflicts\telapsed_ms\tverdict\treason").unwrap();
    let seconds = limit("DATATYPE_CASE_SECONDS", 120);
    let deadline = limit("DATATYPE_STOP_AT_UNIX", u64::MAX);
    let budget = usize::try_from(limit("DATATYPE_PREPARE_BUDGET", 1_000_000)).unwrap();
    let mut answered = 0;
    let mut pending = 0;
    let mut undecided = 0;
    let mut stopped_count = 0;
    let mut wrong = 0;
    let mut steps = 0;
    let mut failed = false;
    for line in manifest.lines().filter(|line| !line.trim().is_empty()) {
        let mut columns = line.split('\t');
        let path = columns.next().unwrap();
        assert!(Path::new(path).is_absolute());
        let expected = columns.next();
        if failed || stopped(deadline) {
            writeln!(rows, "{}\t{}\tunknown\tfalse\t0\t0\t0\t0\t0\t0\t0\t0\t0\t0\t0\t0\t0\t0\tfalse\t0\tfalse\t0\t0\tstopped\t{}",
                sanitized(path), expected.unwrap_or("unknown"),
                if failed { "previous wrong answer" } else { "batch deadline" }).unwrap();
            rows.flush().unwrap();
            stopped_count += 1;
            continue;
        }
        let begin = Instant::now();
        let source = std::fs::read_to_string(path).unwrap();
        let expected = expected.unwrap_or_else(|| recorded_status(&source));
        let control = CheckControl::new(&CheckLimits {
            timeout: Some(Duration::from_secs(seconds)),
            cancellation: None,
        });
        let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            solve_str_with_control(&source, Rc::new(control), budget)
        }));
        let (status, evaluated, checked, conflicts, mut reason, proof, receipt_available) =
            match result {
                Ok(Ok(run)) => (
                    run.status,
                    run.model_evaluated,
                    run.checked_steps,
                    run.conflicts,
                    run.reason.unwrap_or_default(),
                    run.proof,
                    true,
                ),
                Ok(Err(reason)) => (
                    "unknown",
                    false,
                    0,
                    0,
                    reason,
                    super::check::Receipt::default(),
                    false,
                ),
                Err(_) => (
                    "unknown",
                    false,
                    0,
                    0,
                    String::from("solver panic"),
                    super::check::Receipt::default(),
                    false,
                ),
            };
        let verdict = if status == "unknown" {
            undecided += 1;
            "undecided"
        } else if matches!(expected, "sat" | "unsat") && status != expected {
            wrong += 1;
            failed = true;
            "wrong"
        } else if status == "sat" && !evaluated {
            pending += 1;
            "model not yet evaluated"
        } else if status == "unsat" && (checked == 0 || !proof.terminal) {
            wrong += 1;
            failed = true;
            "unchecked unsat"
        } else if expected == "unknown" {
            undecided += 1;
            reason = String::from("reference not yet checked");
            "undecided"
        } else {
            answered += 1;
            "answered"
        };
        steps += checked;
        let datatype_steps: usize = proof.datatype.iter().sum();
        let schemas = proof
            .datatype
            .iter()
            .map(usize::to_string)
            .collect::<Vec<_>>()
            .join("\t");
        writeln!(rows, "{}\t{expected}\t{status}\t{evaluated}\t{checked}\t{datatype_steps}\t{schemas}\t{}\t{}\t{}\t{}\t{}\t{}\t{receipt_available}\t{conflicts}\t{}\t{verdict}\t{}",
            sanitized(path), proof.euf_steps, proof.rup, proof.seed_reintroductions, proof.assumption_reintroductions, proof.terminal, proof.records_consumed, begin.elapsed().as_millis(), sanitized(&reason)).unwrap();
        rows.flush().unwrap();
    }
    println!("library answered {answered}, model not yet evaluated {pending}, undecided {undecided}, stopped {stopped_count}, wrong {wrong}, checked steps {steps}");
    assert_eq!(wrong, 0, "see {output}");
}
