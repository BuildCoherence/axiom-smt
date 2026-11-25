//! The library harness of the driver: one script file per process, named
//! by `STR_LIBRARY_FILE`, decided under a 20 s control (or
//! `STR_LIBRARY_SECONDS`); one `ROW` line: the path, the answer, its reason
//! and the milliseconds taken.

use std::time::{Duration, Instant};

use super::*;
use crate::query::CheckLimits;

#[test]
#[ignore = "a library harness, run one file at a time"]
fn library_file() {
    let Some(path) = std::env::var_os("STR_LIBRARY_FILE") else {
        return;
    };
    let seconds = std::env::var("STR_LIBRARY_SECONDS")
        .ok()
        .and_then(|s| s.parse().ok())
        .unwrap_or(20);
    let path = path.to_string_lossy().into_owned();
    let start = Instant::now();
    let (answer, reason) = match std::fs::read_to_string(&path) {
        Err(error) => ("error".to_owned(), format!("read: {error}")),
        Ok(text) => {
            let control = Rc::new(CheckControl::new(&CheckLimits {
                timeout: Some(Duration::from_secs(seconds)),
                ..CheckLimits::default()
            }));
            match decide_script(&text, &control) {
                Ok(ScriptAnswer::Sat) => ("sat".to_owned(), String::new()),
                Ok(ScriptAnswer::Unsat) => ("unsat".to_owned(), String::new()),
                Ok(ScriptAnswer::Unknown(why)) => ("unknown".to_owned(), format!("{why:?}")),
                Ok(ScriptAnswer::Stopped(reason)) => ("stopped".to_owned(), format!("{reason:?}")),
                Err(error) => ("error".to_owned(), format!("{error:?}")),
            }
        }
    };
    let reason: String = reason
        .chars()
        .map(|c| if c == '\t' || c == '\n' { ' ' } else { c })
        .take(300)
        .collect();
    println!(
        "ROW\t{path}\t{answer}\t{reason}\t{}",
        start.elapsed().as_millis()
    );
}
