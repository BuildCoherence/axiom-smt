//! The library drivers over the product decision: per file a typed outcome
//! and its wall seconds. Manual (ignored); the gate's lib suite does not run
//! the libraries. One file per process: the library runner starts one process
//! per file under its own limits, so a file that ends its process names itself.

use std::io::Write;
use std::rc::Rc;
use std::time::{Duration, Instant};

use super::{decide, decide_on, decide_within, Route, NODE_BUDGET};
use crate::check_control::CheckControl;
use crate::query::CheckLimits;

use crate::engine::theory::lra::join::Decision;

pub(super) fn decision_text(decision: &Decision) -> String {
    match decision {
        Decision::CheckedSat => "checked-sat".to_string(),
        Decision::CheckedUnsat => "checked-unsat".to_string(),
        Decision::UncertifiedUnsat => "uncertified-unsat".to_string(),
        Decision::Incomplete(reason) => format!("incomplete({reason})"),
        Decision::Refused(reason) => format!("refused({reason})"),
        Decision::Stopped(phase, reason) => format!("stopped({phase:?},{reason:?})"),
        Decision::Rejected(reason) => format!("rejected({reason})"),
    }
}

/// One file to one row: path, decision, wall seconds, appended to the
/// output (LRA_SCRIPT_FILE, LRA_SCRIPT_OUTPUT, LRA_SCRIPT_SECONDS); the
/// build's route, or the uncertified one when LRA_SCRIPT_ROUTE is
/// `uncertified`.
#[test]
#[ignore]
fn join_file() {
    let path = std::env::var("LRA_SCRIPT_FILE").expect("file");
    let output_path = std::env::var("LRA_SCRIPT_OUTPUT").expect("output path");
    let seconds = std::env::var("LRA_SCRIPT_SECONDS")
        .ok()
        .and_then(|value| value.parse().ok())
        .unwrap_or(10);
    let control = Rc::new(CheckControl::new(&CheckLimits {
        timeout: Some(Duration::from_secs(seconds)),
        ..CheckLimits::default()
    }));
    let start = Instant::now();
    let route = match std::env::var("LRA_SCRIPT_ROUTE").as_deref() {
        Ok("uncertified") => Route::Uncertified,
        _ => Route::BUILD,
    };
    let mut file = std::fs::File::open(&path).unwrap();
    let decision = decide_on(&mut file, control, usize::MAX, route);
    let elapsed = start.elapsed().as_secs_f64();
    let text = decision_text(&decision).replace(['\n', '\t'], " ");
    let mut output = std::fs::OpenOptions::new()
        .create(true)
        .append(true)
        .open(&output_path)
        .unwrap();
    writeln!(output, "{path}\t{text}\t{elapsed:.6}").unwrap();
}

/// A list of generated scripts, each to one row (LRA_SCRIPT_PATHS,
/// LRA_SCRIPT_OUTPUT); resumable: a script already in the output is skipped.
#[test]
#[ignore]
fn join_list() {
    let list = std::env::var("LRA_SCRIPT_PATHS").expect("path list");
    let output_path = std::env::var("LRA_SCRIPT_OUTPUT").expect("output path");
    let previous = std::fs::read_to_string(&output_path).unwrap_or_default();
    let done: std::collections::HashSet<&str> = previous
        .lines()
        .filter_map(|line| line.split('\t').next())
        .collect();
    let mut output = std::fs::OpenOptions::new()
        .create(true)
        .append(true)
        .open(&output_path)
        .unwrap();
    for path in std::fs::read_to_string(&list).unwrap().lines() {
        if path.trim().is_empty() || done.contains(path) {
            continue;
        }
        let control = Rc::new(CheckControl::new(&CheckLimits {
            timeout: Some(Duration::from_secs(10)),
            ..CheckLimits::default()
        }));
        let start = Instant::now();
        let mut file = std::fs::File::open(path).unwrap();
        let decision = decide(&mut file, control, usize::MAX);
        let elapsed = start.elapsed().as_secs_f64();
        let text = decision_text(&decision).replace(['\n', '\t'], " ");
        writeln!(output, "{path}\t{text}\t{elapsed:.6}").unwrap();
        output.flush().unwrap();
    }
}

#[path = "join_plants.rs"]
mod join_plants;

#[path = "join_stops.rs"]
mod join_stops;

#[path = "join_ites.rs"]
mod join_ites;

#[path = "join_default_plants.rs"]
mod join_default_plants;
