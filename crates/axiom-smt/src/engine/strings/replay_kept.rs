//! The reference table's rows that the two solvers kept apart, run through
//! the kernel and compared against Z3's answer, which the table recorded.
//! Ignored: it needs the table at the crate root; Z3 witness confirmation
//! is on only when its binary is named in the environment.

use std::fs;
use std::path::PathBuf;

use crate::check_control::CheckControl;
use crate::engine::nfa::NfaBudget;
use crate::engine::strings::replay_smt::{self, Confirm};
use crate::engine::strings::table_tests::parse_dsl;
use crate::engine::strings::{decide, Verdict};
use crate::query::CheckLimits;
use crate::regular_language::CodePoint;

const FIXTURE: &str = "tests/fixtures/strings-membership/reference-vectors.tsv";

/// The states budget of the table test, which answered every kept-apart
/// row's shape within the reference runs.
const KEPT_STATES: u32 = 4_000_000;

fn hex_word(w: &[CodePoint]) -> String {
    w.iter()
        .map(|c| format!("{:x}", c.as_u32()))
        .collect::<Vec<_>>()
        .join(" ")
}

#[test]
#[ignore = "needs the reference table at the crate root"]
fn kept_apart_rows_against_the_z3_answer() {
    let text = fs::read_to_string(FIXTURE).expect("the table is tracked in the repository");
    let mut rows: Vec<(String, String, String)> = Vec::new();
    for line in text.lines() {
        if line.starts_with('#') || line.is_empty() {
            continue;
        }
        let mut c = line.split('\t');
        let (Some(id), Some(cons), Some(expected), Some(_cvc5), Some(z3)) =
            (c.next(), c.next(), c.next(), c.next(), c.next())
        else {
            continue;
        };
        // The kept-apart rows are the ones with no agreed expected answer.
        if expected.is_empty() {
            rows.push((id.to_owned(), cons.to_owned(), z3.to_owned()));
        }
    }
    assert_eq!(rows.len(), 41, "the kept-apart rows are forty-one");

    let Some(out) = std::env::var("STRMEMB_KEPT_OUT").ok() else {
        eprintln!("STRMEMB_KEPT_OUT unset; writing nothing");
        return;
    };
    let out = PathBuf::from(out);
    let scratch = out
        .parent()
        .map(PathBuf::from)
        .unwrap_or_else(|| PathBuf::from("."));
    let z3_bin = std::env::var("STRMEMB_KEPT_Z3_BIN").ok();

    let budget = NfaBudget::new(
        KEPT_STATES,
        KEPT_STATES.saturating_mul(4),
        KEPT_STATES as u64 * 1_000_000,
    );
    let control = CheckControl::new(&CheckLimits::default());
    let mut lines = vec!["id\tz3\tours\tdetail".to_owned()];
    let mut agreed = 0usize;

    for (id, cons_dsl, z3) in &rows {
        let cons = parse_dsl(cons_dsl);
        match decide(&cons, budget, &control) {
            Ok(Verdict::Witness(w)) => {
                if *z3 == "sat" {
                    agreed += 1;
                }
                let mut detail = format!("witness={}", hex_word(&w));
                if let Some(bin) = &z3_bin {
                    // One SMT-LIB file: every constraint over x, the witness
                    // equality, and a check-sat; the kernel's witness is
                    // confirmed outside this code.
                    let mut t = String::from("(set-logic QF_S)\n(declare-fun x () String)\n");
                    for c in &cons {
                        t.push_str(&format!("{}\n", replay_smt::constraint_lit(c, "x")));
                    }
                    t.push_str(&format!(
                        "(assert (= x {}))\n(check-sat)\n",
                        replay_smt::word_lit(&w)
                    ));
                    let file = scratch.join(format!("kept-{id}.smt2"));
                    if fs::write(&file, t).is_ok() {
                        let c = replay_smt::run_solver(bin, &file);
                        let _ = fs::remove_file(&file);
                        detail.push_str(match c {
                            Confirm::Sat => " z3-confirmed",
                            Confirm::Unsat => " z3-confirms-unsat",
                            Confirm::Unanswered => " z3-unanswered",
                        });
                    } else {
                        detail.push_str(" z3-unwritten");
                    }
                }
                lines.push(format!("{id}\t{z3}\tsat\t{detail}"));
            }
            Ok(Verdict::Empty { core, quality }) => {
                if *z3 == "unsat" {
                    agreed += 1;
                }
                lines.push(format!(
                    "{id}\t{z3}\tunsat\tcore={core:?} quality={quality:?}"
                ));
            }
            Ok(other) => {
                lines.push(format!("{id}\t{z3}\tunknown\t{other:?}"));
            }
            Err(e) => {
                lines.push(format!("{id}\t{z3}\tunknown\terror={e:?}"));
            }
        }
    }
    if let Some(parent) = out.parent() {
        let _ = fs::create_dir_all(parent);
    }
    fs::write(&out, lines.join("\n") + "\n").expect("the kept-apart output is writable");
    eprintln!("kept-apart rows: agreed {agreed} of {}", rows.len());
}
