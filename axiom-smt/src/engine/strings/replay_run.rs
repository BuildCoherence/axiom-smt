//! The replay run: each sample membership file listed in the list file is
//! read, decided, confirmed against the two solvers, and written to a TSV
//! row. Ignored: it needs the corpus, the reference runs, and the solver
//! binaries, passed in by environment.

use std::collections::HashMap;
use std::fs;
use std::io::{BufWriter, Write};
use std::path::{Path, PathBuf};
use std::time::Instant;

use crate::engine::strings::replay::decide_file;
use crate::engine::strings::replay_reader::FileModel;
use crate::engine::strings::replay_smt::{self, Confirm};

const DEFAULT_LIST: &str = "tests/fixtures/strings-membership/replay.txt";
const DEFAULT_STATES: &str = "10000";

fn env_or(var: &str, default: &str) -> String {
    std::env::var(var).unwrap_or_else(|_| default.to_owned())
}

/// A TSV row from a reference results file: relative path to answer.
fn load_answers(path: &Option<String>) -> HashMap<String, String> {
    let mut m = HashMap::new();
    if let Some(p) = path {
        if let Ok(text) = fs::read_to_string(p) {
            for line in text.lines() {
                let mut c = line.split('\t');
                if let (Some(_solver), Some(rel), Some(ans)) = (c.next(), c.next(), c.next()) {
                    m.insert(rel.trim().to_owned(), ans.trim().to_owned());
                }
            }
        }
    }
    m
}

fn json_field(line: &str, field: &str) -> Option<String> {
    let key = format!("\"{field}\"");
    let i = line.find(&key)?;
    let rest = &line[i + key.len()..];
    let colon = rest.find(':')?;
    let rest = rest[colon + 1..].trim_start();
    let rest = rest.strip_prefix('"')?;
    let end = rest.find('"')?;
    Some(rest[..end].to_owned())
}

/// The classify file: relative path to the class, the declared status, and
/// the largest estimated regex state count (a regex of the file with at
/// least this many states).
struct ClassInfo {
    class: String,
    status: Option<String>,
    max_regex_states: u64,
}

fn load_classes(path: &Option<String>) -> HashMap<String, ClassInfo> {
    let mut m = HashMap::new();
    if let Some(p) = path {
        if let Ok(text) = fs::read_to_string(p) {
            for line in text.lines() {
                let path = match json_field(line, "path") {
                    Some(p) => p,
                    None => continue,
                };
                let rel = match path.strip_prefix("extract/") {
                    Some(r) => r.to_owned(),
                    None => path,
                };
                let class = json_field(line, "class").unwrap_or_default();
                let status = json_field(line, "status");
                // The largest "states": number over the file's regex sizes;
                // the field is a JSON object per regex, so the largest of
                // the numbers following "states": is the maximum.
                let mut max_states = 0u64;
                let mut rest = line;
                while let Some(i) = rest.find("\"states\"") {
                    let rest2 = &rest[i + 8..];
                    let colon = match rest2.find(':') {
                        Some(c) => c,
                        None => break,
                    };
                    let digits: String = rest2[colon + 1..]
                        .chars()
                        .skip_while(|c| !c.is_ascii_digit())
                        .take_while(|c| c.is_ascii_digit())
                        .collect();
                    if let Ok(s) = digits.parse::<u64>() {
                        max_states = max_states.max(s);
                    }
                    rest = rest2;
                }
                m.insert(
                    rel,
                    ClassInfo {
                        class,
                        status,
                        max_regex_states: max_states,
                    },
                );
            }
        }
    }
    m
}

fn shape_of(model: &FileModel) -> &'static str {
    let pure = model.asserts.iter().all(replay_single_atom);
    if !pure {
        "by-cases"
    } else if model.string_vars.len() == 1 {
        "one-variable"
    } else {
        "independent"
    }
}

fn replay_single_atom(t: &crate::engine::strings::replay_reader::Bterm) -> bool {
    match t {
        crate::engine::strings::replay_reader::Bterm::Atom(_)
        | crate::engine::strings::replay_reader::Bterm::True
        | crate::engine::strings::replay_reader::Bterm::False => true,
        crate::engine::strings::replay_reader::Bterm::Not(b) => {
            matches!(**b, crate::engine::strings::replay_reader::Bterm::Atom(_))
        }
        _ => false,
    }
}

fn write_row(w: &mut BufWriter<fs::File>, row: &[String]) {
    for (i, f) in row.iter().enumerate() {
        if i > 0 {
            w.write_all(b"\t").expect("the output file is open");
        }
        w.write_all(f.as_bytes()).expect("the output file is open");
    }
    w.write_all(b"\n").expect("the output file is open");
}

fn hex_word(w: &[crate::regular_language::CodePoint]) -> String {
    w.iter()
        .map(|c| format!("{:x}", c.as_u32()))
        .collect::<Vec<_>>()
        .join(" ")
}

#[test]
#[ignore = "needs the SMT-LIB corpus under STRMEMB_REPLAY_ROOT and the reference runs"]
fn replay_membership_files() {
    let Some(root) = std::env::var("STRMEMB_REPLAY_ROOT").ok() else {
        eprintln!("STRMEMB_REPLAY_ROOT unset; replaying nothing");
        return;
    };
    let Some(out) = std::env::var("STRMEMB_REPLAY_OUT").ok() else {
        eprintln!("STRMEMB_REPLAY_OUT unset; writing nothing");
        return;
    };
    let states: u32 = env_or("STRMEMB_REPLAY_STATES", DEFAULT_STATES)
        .parse()
        .expect("a states budget");
    let cvc5_ans = load_answers(&std::env::var("STRMEMB_REPLAY_CVC5").ok());
    let z3_ans = load_answers(&std::env::var("STRMEMB_REPLAY_Z3").ok());
    let classes = load_classes(&std::env::var("STRMEMB_REPLAY_CLASSES").ok());
    let cvc5_bin = std::env::var("STRMEMB_CVC5_BIN").ok();
    let z3_bin = std::env::var("STRMEMB_Z3_BIN").ok();
    let Some(scratch_env) = std::env::var("STRMEMB_REPLAY_SCRATCH").ok() else {
        eprintln!("STRMEMB_REPLAY_SCRATCH unset; running nothing");
        return;
    };
    let scratch = PathBuf::from(scratch_env);
    fs::create_dir_all(&scratch).expect("the scratch directory is creatable");

    let budget = super::replay::budget_of(states);
    let list = fs::read_to_string(Path::new(&env_or("STRMEMB_REPLAY_LIST", DEFAULT_LIST)))
        .expect("the replay list is tracked in the repository");
    let rels: Vec<String> = list
        .lines()
        .map(|l| l.trim().to_owned())
        .filter(|l| !l.is_empty() && !l.starts_with('#'))
        .collect();

    let file = fs::File::create(&out).expect("the replay output file");
    let mut w = BufWriter::new(file);
    write_row(
        &mut w,
        &[
            "path".into(),
            "class".into(),
            "shape".into(),
            "status".into(),
            "cvc5".into(),
            "z3".into(),
            "ours".into(),
            "witness".into(),
            "core".into(),
            "quality".into(),
            "seconds".into(),
            "max_states".into(),
            "cvconfirm".into(),
            "z3confirm".into(),
            "detail".into(),
        ],
    );

    let mut shapes = HashMap::new();
    let mut verdicts = HashMap::new();
    let mut read_fail = 0usize;
    let mut wildcard_answered = 0usize;
    let mut wildcard_total = 0usize;
    let mut within_1s = 0usize;
    let mut within_20s = 0usize;
    let mut flags = HashMap::new();

    for rel in &rels {
        let full = PathBuf::from(&root).join(rel);
        let info = classes.get(rel);
        let class = info.map(|c| c.class.as_str()).unwrap_or("-");
        let mut detail = String::new();
        let t0 = Instant::now();
        let model = match super::replay_reader::read_file(&full.to_string_lossy()) {
            Ok(m) => m,
            Err(reason) => {
                read_fail += 1;
                let row = vec![
                    rel.clone(),
                    class.to_owned(),
                    format!("not-read:{reason}"),
                    info.and_then(|c| c.status.clone()).unwrap_or_default(),
                    cvc5_ans.get(rel).cloned().unwrap_or_default(),
                    z3_ans.get(rel).cloned().unwrap_or_default(),
                    "not-read".into(),
                    String::new(),
                    String::new(),
                    String::new(),
                    "0".into(),
                    String::new(),
                    String::new(),
                    String::new(),
                    reason.to_string(),
                ];
                write_row(&mut w, &row);
                continue;
            }
        };
        let shape = shape_of(&model);
        *shapes.entry(shape.to_owned()).or_insert(0) += 1;
        let (decision, max_states) = decide_file(&model, budget);
        let seconds = t0.elapsed().as_secs_f64();
        *verdicts.entry(decision.verdict.to_owned()).or_insert(0) += 1;
        if decision.verdict == "unknown" {
            if decision.over_budget {
                detail.push_str("budget;");
            } else {
                detail.push_str("invalid;");
            }
        }
        if seconds <= 1.0 {
            within_1s += 1;
        }
        if seconds <= 20.0 {
            within_20s += 1;
        }
        if info.map(|c| c.max_regex_states >= 10_000).unwrap_or(false) {
            wildcard_total += 1;
            if decision.verdict == "sat" || decision.verdict == "unsat" {
                wildcard_answered += 1;
            }
        }
        // Compare against the declared status and the reference answers. A
        // disagreement means we answered and the other side answered
        // differently; not answering where the status declares an answer is
        // counted apart.
        let answered = decision.verdict == "sat" || decision.verdict == "unsat";
        let st = model.status.as_deref().unwrap_or("");
        if matches!(st, "sat" | "unsat") {
            if answered && st != decision.verdict {
                detail.push_str("disagrees-with-status;");
                *flags.entry("disagrees-with-status".to_owned()).or_insert(0) += 1;
            } else if !answered {
                detail.push_str("missed-status;");
                *flags.entry("missed-status".to_owned()).or_insert(0) += 1;
            }
        }
        let cv = cvc5_ans.get(rel).map(String::as_str).unwrap_or("");
        let z = z3_ans.get(rel).map(String::as_str).unwrap_or("");
        if answered && !cv.is_empty() && cv != decision.verdict {
            detail.push_str("disagrees-cvc5;");
            *flags.entry("disagrees-cvc5".to_owned()).or_insert(0) += 1;
        }
        if answered && !z.is_empty() && z != decision.verdict {
            detail.push_str("disagrees-z3;");
            *flags.entry("disagrees-z3".to_owned()).or_insert(0) += 1;
        }
        if answered && !cv.is_empty() && cv == z && cv != decision.verdict {
            detail.push_str("disagrees-both;");
            *flags.entry("disagrees-both".to_owned()).or_insert(0) += 1;
        }
        if decision.verdict == "unsat" {
            if st == "unsat" || cv == "unsat" || z == "unsat" {
                *flags.entry("unsat-agree".to_owned()).or_insert(0) += 1;
            } else if cv.is_empty() && z.is_empty() && !matches!(st, "sat" | "unsat") {
                detail.push_str("ours-alone;");
                *flags.entry("ours-alone".to_owned()).or_insert(0) += 1;
            } else {
                detail.push_str("unsat-unconfirmed;");
                *flags.entry("unsat-unconfirmed".to_owned()).or_insert(0) += 1;
            }
        }
        // Confirm every sat answer outside this code.
        let (cc, zc) = if decision.verdict == "sat" && (cvc5_bin.is_some() || z3_bin.is_some()) {
            let text = fs::read_to_string(&full).expect("the file was just read");
            let name = full
                .file_name()
                .expect("a file name")
                .to_string_lossy()
                .to_string();
            let named: Vec<(String, Vec<crate::regular_language::CodePoint>)> = decision
                .witnesses
                .iter()
                .map(|(v, w)| (model.string_vars[*v].clone(), w.clone()))
                .collect();
            let tag = format!("{:08x}", replay_smt::hash_pub(rel.as_str()));
            replay_smt::confirm_witnesses(
                &scratch,
                &tag,
                &name,
                &text,
                &named,
                cvc5_bin.as_deref(),
                z3_bin.as_deref(),
            )
        } else {
            (Confirm::Unanswered, Confirm::Unanswered)
        };
        let witness = if decision.verdict == "sat" {
            decision
                .witnesses
                .iter()
                .map(|(v, w)| format!("{}={}", model.string_vars[*v], hex_word(w)))
                .collect::<Vec<_>>()
                .join(",")
        } else {
            String::new()
        };
        let row = vec![
            rel.clone(),
            class.to_owned(),
            shape.to_owned(),
            model.status.clone().unwrap_or_default(),
            cv.to_owned(),
            z.to_owned(),
            decision.verdict.to_owned(),
            witness,
            decision
                .core
                .iter()
                .map(|i| i.to_string())
                .collect::<Vec<_>>()
                .join(","),
            decision.quality.clone(),
            format!("{seconds:.4}"),
            max_states.to_string(),
            format!("{cc:?}"),
            format!("{zc:?}"),
            detail,
        ];
        write_row(&mut w, &row);
    }
    let _ = w.flush();

    for (k, v) in shapes {
        eprintln!("shape {k}: {v}");
    }
    for (k, v) in verdicts {
        eprintln!("verdict {k}: {v}");
    }
    eprintln!("not read: {read_fail}");
    eprintln!("wildcards (max estimated regex states >= 10000): {wildcard_total}, answered {wildcard_answered}");
    eprintln!("answered within 1 s: {within_1s}; within 20 s: {within_20s}");
    for (k, v) in flags {
        eprintln!("flag {k}: {v}");
    }
    eprintln!("wrote {out}");
}
