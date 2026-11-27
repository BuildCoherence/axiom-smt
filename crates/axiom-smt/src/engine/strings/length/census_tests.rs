//! The census run: each listed library file read and decided under a
//! per-file time bound, one row per file for the comparison against the
//! declared status and the reference solvers.

use std::io::Write as _;
use std::rc::Rc;
use std::time::{Duration, Instant};

use super::generated_tests::verdict_row;
use super::reader::read_script;
use super::solve;
use super::tests::budgets;
use crate::check_control::CheckControl;
use crate::query::CheckLimits;

/// Decides every file listed in `LENGTH_CENSUS_LIST` and writes
/// `LENGTH_CENSUS_OUT`: file, answer, detail, declared status,
/// milliseconds.
#[test]
#[ignore = "runs the library census"]
fn census_files_are_decided() {
    let list = std::env::var("LENGTH_CENSUS_LIST").expect("LENGTH_CENSUS_LIST");
    let out = std::env::var("LENGTH_CENSUS_OUT").expect("LENGTH_CENSUS_OUT");
    let seconds: u64 = std::env::var("LENGTH_CENSUS_SECONDS").map_or(10, |s| s.parse().unwrap());
    let mut rows = std::fs::File::create(out).expect("the census rows");
    for path in std::fs::read_to_string(list).expect("the list").lines() {
        let started = Instant::now();
        let text = std::fs::read_to_string(path).expect("a listed file");
        let (answer, detail, status) = match read_script(&text) {
            Err(reason) => ("refused", format!("read: {reason}"), String::new()),
            Ok(read) => {
                let control = Rc::new(CheckControl::new(&CheckLimits {
                    timeout: Some(Duration::from_secs(seconds)),
                    ..Default::default()
                }));
                let (answer, detail) = verdict_row(&solve(&read.script, &budgets(), &control));
                (answer, detail, read.status.unwrap_or_default())
            }
        };
        let ms = started.elapsed().as_millis();
        writeln!(rows, "{path}\t{answer}\t{detail}\t{status}\t{ms}").expect("a census row");
    }
}
