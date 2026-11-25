//! Encodes words, regular expressions, and constraint sets as SMT-LIB text,
//! and runs one confirmation over a membership file with the reference
//! solvers. The encoding is what the solvers read back: every code point
//! outside the printable ASCII range, and the two characters that need
//! escaping, is written as a `\u{hex}` escape; the doubled quote is the
//! crate's rule for a literal quote.

use std::path::Path;
use std::process::Command;
use std::time::{Duration, Instant};

use crate::engine::strings::{Constraint, ConstraintKind, RegExpr};
use crate::regular_language::CodePoint;

/// The wall limit of one confirmation solver run.
const RUN_LIMIT: Duration = Duration::from_secs(60);

/// One code point as an SMT-LIB string literal fragment.
fn cp_lit(cp: CodePoint) -> String {
    let n = cp.as_u32();
    if (0x20..0x7f).contains(&n) && n != 0x22 && n != 0x5c {
        (n as u8 as char).to_string()
    } else {
        format!("\\u{{{n:x}}}")
    }
}

/// A word as a complete SMT-LIB string literal, quotes included.
pub(crate) fn word_lit(word: &[CodePoint]) -> String {
    let mut s = String::from("\"");
    for cp in word {
        s.push_str(&cp_lit(*cp));
    }
    s.push('"');
    s
}

/// A regular expression as SMT-LIB text, with the balanced binary trees
/// spelled as nested binary operators.
pub(crate) fn regex_lit(e: &RegExpr) -> String {
    match e {
        RegExpr::None => "re.none".to_owned(),
        RegExpr::All => "re.all".to_owned(),
        RegExpr::AllChar => "re.allchar".to_owned(),
        RegExpr::ToRe { word } => format!("(str.to_re {})", word_lit(word)),
        RegExpr::Range { lo, hi } => {
            format!("(re.range (char {}) (char {}))", lo.as_u32(), hi.as_u32())
        }
        RegExpr::Comp(e) => format!("(re.comp {})", regex_lit(e)),
        RegExpr::Star(e) => format!("(re.* {})", regex_lit(e)),
        RegExpr::Plus(e) => format!("(re.+ {})", regex_lit(e)),
        RegExpr::Opt(e) => format!("(re.opt {})", regex_lit(e)),
        RegExpr::Pow { exponent, base } => {
            // The standard has no re.pow; the loop with equal bounds is the
            // same language.
            format!("(re.loop {exponent} {exponent} {})", regex_lit(base))
        }
        RegExpr::Loop { lower, upper, base } => {
            format!("(re.loop {lower} {upper} {})", regex_lit(base))
        }
        RegExpr::Diff { e0, e1 } => format!("(re.diff {} {})", regex_lit(e0), regex_lit(e1)),
        RegExpr::Union { e0, e1 } => format!("(re.union {} {})", regex_lit(e0), regex_lit(e1)),
        RegExpr::Inter { e0, e1 } => format!("(re.inter {} {})", regex_lit(e0), regex_lit(e1)),
        RegExpr::Concat { e0, e1 } => {
            format!("(re.concat {} {})", regex_lit(e0), regex_lit(e1))
        }
    }
}

/// One constraint over the variable `x` as an SMT-LIB assert line.
pub(crate) fn constraint_lit(c: &Constraint, x: &str) -> String {
    match &c.kind {
        ConstraintKind::In { expr } => format!("(str.in_re {x} {})", regex_lit(expr)),
        ConstraintKind::NotIn { expr } => {
            format!("(not (str.in_re {x} {}))", regex_lit(expr))
        }
        ConstraintKind::Equal { word } => format!("(= {x} {})", word_lit(word)),
        ConstraintKind::NotEqual { word } => format!("(not (= {x} {}))", word_lit(word)),
    }
}

/// The confirmation text: the original file, then for every variable an
/// equality to its witness word, then a final `check-sat`. The original
/// file's own trailing check-sat, if any, answers the original file; the
/// answer we read is the last one, which is the answer with the witness
/// equalities in force.
pub(crate) fn confirmation_text(text: &str, witnesses: &[(String, Vec<CodePoint>)]) -> String {
    let mut out = String::with_capacity(text.len() + 256);
    out.push_str(text);
    for (name, word) in witnesses {
        out.push_str(&format!("\n(assert (= {name} {}))\n", word_lit(word)));
    }
    out.push_str("\n(check-sat)\n");
    out
}

/// The answer of one solver run: sat, unsat, or nothing (a timeout, an error,
/// or an unrecognized answer).
#[derive(Debug)]
pub(crate) enum Confirm {
    Sat,
    Unsat,
    Unanswered,
}

/// A short, stable 32-bit hash of a file name, as hex, for scratch-file tags.
pub(crate) fn hash_pub(s: &str) -> u64 {
    let mut h: u64 = 0xcbf2_9ce4_8422_2325;
    for b in s.bytes() {
        h ^= b as u64;
        h = h.wrapping_mul(0x0000_0100_0000_01b3);
    }
    h
}

/// Runs one solver on the confirmation file with the wall limit, and reports
/// its answer.
pub(crate) fn run_solver(bin: &str, file: &Path) -> Confirm {
    let mut child = match Command::new(bin)
        .arg(file)
        .env("LANG", "C")
        .stdout(std::process::Stdio::piped())
        .stderr(std::process::Stdio::null())
        .spawn()
    {
        Ok(c) => c,
        Err(_) => return Confirm::Unanswered,
    };
    let t0 = Instant::now();
    loop {
        match child.try_wait() {
            Ok(Some(_status)) => {
                let out = child
                    .stdout
                    .take()
                    .and_then(|mut s| {
                        let mut buf = String::new();
                        std::io::Read::read_to_string(&mut s, &mut buf)
                            .ok()
                            .map(|_l| buf)
                    })
                    .unwrap_or_default();
                let line = out
                    .lines()
                    .rev()
                    .find(|l| l.trim() == "sat" || l.trim() == "unsat")
                    .unwrap_or("");
                if line.contains("unsat") {
                    return Confirm::Unsat;
                }
                if line.contains("sat") {
                    return Confirm::Sat;
                }
                return Confirm::Unanswered;
            }
            Ok(None) => {
                if t0.elapsed() >= RUN_LIMIT {
                    let _ = child.kill();
                    let _ = child.wait();
                    return Confirm::Unanswered;
                }
                std::thread::sleep(Duration::from_millis(20));
            }
            Err(_) => return Confirm::Unanswered,
        }
    }
}

/// Writes the confirmation file under the caller's scratch directory and
/// runs both solvers on it. The file name carries the caller's tag so the
/// runs do not collide.
pub(crate) fn confirm_witnesses(
    scratch: &Path,
    tag: &str,
    original_name: &str,
    original_text: &str,
    witnesses: &[(String, Vec<CodePoint>)],
    cvc5: Option<&str>,
    z3: Option<&str>,
) -> (Confirm, Confirm) {
    let body = confirmation_text(original_text, witnesses);
    let dir = scratch.join("confirmations");
    if std::fs::create_dir_all(&dir).is_err() {
        return (Confirm::Unanswered, Confirm::Unanswered);
    }
    let stem = original_name.trim_end_matches(".smt2");
    let file = dir.join(format!("{stem}.{tag}.smt2"));
    if std::fs::write(&file, body).is_err() {
        return (Confirm::Unanswered, Confirm::Unanswered);
    }
    let c = cvc5
        .map(|b| run_solver(b, &file))
        .unwrap_or(Confirm::Unanswered);
    let z = z3
        .map(|b| run_solver(b, &file))
        .unwrap_or(Confirm::Unanswered);
    let _ = std::fs::remove_file(&file);
    (c, z)
}
