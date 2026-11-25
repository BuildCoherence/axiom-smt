//! Helpers shared by the integration tests.

use std::io::{ErrorKind, Write};
use std::process::{Command, Output, Stdio};

pub fn transcript(script: &str, args: &[&str]) -> Output {
    let mut child = Command::new(env!("CARGO_BIN_EXE_axiom-smt"))
        .args(args)
        .stdin(if script.is_empty() {
            Stdio::null()
        } else {
            Stdio::piped()
        })
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    if let Some(mut input) = child.stdin.take() {
        if let Err(error) = input.write_all(script.as_bytes()) {
            assert_eq!(error.kind(), ErrorKind::BrokenPipe, "{error}");
        }
    }
    child.wait_with_output().unwrap()
}

/// Holes of [`pigeonhole_script`]; one more pigeon than holes.
pub const PIGEON_HOLES: usize = 11;

/// The Boolean saying pigeon `pigeon` sits in hole `hole`.
pub fn pigeon(pigeon: usize, hole: usize) -> String {
    format!("p_{pigeon}_{hole}")
}

/// Declarations and assertions of the pigeonhole principle for [`PIGEON_HOLES`] holes:
/// unsatisfiable and exponentially hard for resolution-based search, so a check under a 1 ms
/// limit always times out, however fast the solver.
pub fn pigeonhole_script() -> String {
    let mut script = String::new();
    for i in 0..=PIGEON_HOLES {
        for j in 0..PIGEON_HOLES {
            script.push_str(&format!("(declare-const {} Bool)", pigeon(i, j)));
        }
    }
    for i in 0..=PIGEON_HOLES {
        let holes: Vec<String> = (0..PIGEON_HOLES).map(|j| pigeon(i, j)).collect();
        script.push_str(&format!("(assert (or {}))", holes.join(" ")));
    }
    for j in 0..PIGEON_HOLES {
        for i in 0..=PIGEON_HOLES {
            for k in i + 1..=PIGEON_HOLES {
                script.push_str(&format!(
                    "(assert (or (not {}) (not {})))",
                    pigeon(i, j),
                    pigeon(k, j)
                ));
            }
        }
    }
    script
}
