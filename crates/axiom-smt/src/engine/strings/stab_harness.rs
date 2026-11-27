//! Test-only harness for the chain-free stabilization decision. It has two
//! drivers, both skipped when their environment is unset:
//!
//! - the real-file driver reads a manifest (label, absolute path, declared
//!   status, class) from `STRSTAB_REAL_MANIFEST`, runs the reader and the
//!   decision over each file, and writes one TSV row per file to
//!   `STRSTAB_REAL_OUT`;
//! - the generated driver emits `STRSTAB_GEN_N` seeded chain-free systems
//!   (SAT and UNSAT, with memberships) as SMT-LIB files under
//!   `STRSTAB_GEN_DIR`, runs the reader and the decision over each, and
//!   writes one TSV row per system to `STRSTAB_GEN_OUT`.
//!
//! The rows carry the harness verdict and the SMT-LIB path to feed the
//! reference solvers; no machine path is baked in. A per-file time bound from
//! `STRSTAB_TIMEOUT_SECS` maps a slow file to `stopped`.

use std::env;
use std::fs;
use std::time::Duration;

use crate::check_control::CheckControl;
use crate::engine::nfa::NfaBudget;
use crate::query::CheckLimits;

use super::stab::{decide_system, Answer, IncompleteReason, System};
use super::stab_reader::{read_file, read_text, Problem};

/// A non-negative random value as a `usize`: on this target `usize` is a
/// `u64`, so any `u64` bound below `2^64` fits.
fn to_usize(v: u64) -> usize {
    usize::try_from(v).expect("a u64 bound fits a usize on this target")
}

/// A non-negative random value as a `u32`: the generator only produces values
/// below `2^32`.
fn to_u32(v: u64) -> u32 {
    u32::try_from(v).expect("a generator value is below 2^32")
}

/// A `usize` bound as the `u64` the PRNG ranges over.
fn bound(n: usize) -> u64 {
    u64::try_from(n).expect("a usize bound fits a u64 on this target")
}

/// An index mixed into the seed: `usize` fits a `u64` on this target.
fn to_seed(i: usize) -> u64 {
    u64::try_from(i).expect("a usize index fits a u64 on this target")
}

/// SplitMix64, a deterministic 64-bit PRNG (no external crate).
#[derive(Clone, Copy)]
struct Rng(u64);

impl Rng {
    fn new(seed: u64) -> Self {
        Self(seed)
    }
    fn next_u64(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E3779B97F4A7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58476D1CE4E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D049BB133111EB);
        z ^ (z >> 31)
    }
    /// A value in `0..n` (uniform enough for generation).
    fn below(&mut self, n: usize) -> u64 {
        if n <= 1 {
            return 0;
        }
        self.next_u64() % bound(n)
    }
    fn bit(&mut self) -> bool {
        self.next_u64() & 1 == 1
    }
}

/// The harness budget and per-file control. The state budget is effectively
/// unbounded (the fragment terminates); the wall-clock bound maps a slow file
/// to a `stopped` answer.
fn control(timeout_secs: u64) -> (NfaBudget, CheckControl) {
    let states = env::var("STRSTAB_STATE_LIMIT")
        .ok()
        .and_then(|s| s.parse().ok())
        .unwrap_or(u32::MAX);
    let edges = env::var("STRSTAB_EDGE_LIMIT")
        .ok()
        .and_then(|s| s.parse().ok())
        .unwrap_or(u32::MAX);
    let work = env::var("STRSTAB_WORK_LIMIT")
        .ok()
        .and_then(|s| s.parse().ok())
        .unwrap_or(u64::MAX);
    let budget = NfaBudget::new(states, edges, work);
    let control = CheckControl::new(&CheckLimits {
        timeout: Some(Duration::from_secs(timeout_secs)),
        cancellation: None,
    });
    (budget, control)
}

/// The witness as `v=cp,cp;v=cp` (decimal code points, empty words as `eps`).
fn format_witness(witness: &[(u32, Vec<crate::regular_language::CodePoint>)]) -> String {
    witness
        .iter()
        .map(|(v, w)| {
            if w.is_empty() {
                format!("{v}=eps")
            } else {
                let cps = w
                    .iter()
                    .map(|c| c.as_u32().to_string())
                    .collect::<Vec<_>>()
                    .join(",");
                format!("{v}={cps}")
            }
        })
        .collect::<Vec<_>>()
        .join(";")
}

/// Classifies a decision into the harness verdict string and a detail field.
fn classify(ans: &Answer) -> (String, String) {
    match ans {
        Answer::Sat { witness } => ("sat".to_string(), format_witness(witness)),
        Answer::Unsat {
            dead_branches,
            branch_tree,
            closures,
            membership_certificate,
        } => (
            "unsat".to_string(),
            format!("dead={dead_branches} tree={branch_tree} closures={closures:?} checked_membership={} members={}",
                membership_certificate.is_some(), membership_certificate.as_ref().map_or(0, |c| c.member_count())),
        ),
        Answer::Incomplete(r) => {
            let verdict = match r {
                IncompleteReason::NotChainFree => "incomplete-not-chain-free",
                IncompleteReason::Budget => "incomplete-budget",
                IncompleteReason::WitnessRecheck => "incomplete-witness-recheck",
                IncompleteReason::UnclosedBranch => "incomplete-unclosed-branch",
                IncompleteReason::CertificateRecheck(_) => "incomplete-certificate-recheck",
                IncompleteReason::UncheckedClosure(_) => "incomplete-unchecked-closure",
                IncompleteReason::LetterRewrite(_) => "incomplete-letter-rewrite",
            };
            (verdict.to_string(), format!("{r:?}"))
        }
        Answer::Stopped => ("stopped".to_string(), String::new()),
    }
}

/// Decides one system and classifies it, catching the rare kernel error as a
/// row so one bad file cannot abort the whole run.
fn decide(system: &System, timeout_secs: u64) -> (String, String) {
    decide_measured(
        system,
        timeout_secs,
        env::var("STRSTAB_MEASUREMENT_OUT").ok().as_deref(),
    )
}

/// Times only the kernel and samples process peak RSS before formatting answer evidence.
fn decide_measured(
    system: &System,
    timeout_secs: u64,
    measurement: Option<&str>,
) -> (String, String) {
    let (budget, control) = control(timeout_secs);
    let started = std::time::Instant::now();
    let result = decide_system(system, budget, &control);
    let elapsed = started.elapsed();
    if let Some(path) = measurement {
        let status =
            fs::read_to_string("/proc/self/status").expect("process memory status is readable");
        fs::write(path, format!("wall_ns\t{}\n{status}", elapsed.as_nanos()))
            .expect("measurement output is writable");
    }
    if let Ok(Answer::Unsat {
        membership_certificate: Some(checked),
        ..
    }) = &result
    {
        if let Ok(path) = env::var("STRSTAB_CERT_OUT") {
            fs::write(
                path,
                format!("Original system: {system:#?}\nChecked closure: {checked:#?}\n"),
            )
            .expect("certificate evidence output is writable");
        }
    }
    match result {
        Ok(ans) => classify(&ans),
        Err(e) => (format!("kernel-error:{e:?}"), String::new()),
    }
}

#[test]
fn measurement_is_written_after_the_decision() {
    let system = read_text(
        "(set-logic QF_S) (declare-fun x () String) (assert (str.in_re x re.all)) (check-sat)",
    )
    .unwrap();
    let path = env::temp_dir().join(format!("membership-measurement-{}", std::process::id()));
    let answer = decide_measured(&system, 60, Some(path.to_str().unwrap()));
    assert_eq!(answer.0, "sat");
    let text = fs::read_to_string(&path).unwrap();
    let nanos: u128 = text
        .lines()
        .next()
        .unwrap()
        .strip_prefix("wall_ns\t")
        .unwrap()
        .parse()
        .unwrap();
    assert!(nanos > 0);
    let peak: u64 = text
        .lines()
        .find_map(|line| line.strip_prefix("VmHWM:"))
        .unwrap()
        .split_whitespace()
        .next()
        .unwrap()
        .parse()
        .unwrap();
    assert!(peak > 0);
    fs::remove_file(path).unwrap();
}

/// Runs the real-file driver, or skips when the manifest is unset.
#[test]
fn harness_real_files() {
    let Some(manifest) = env::var("STRSTAB_REAL_MANIFEST")
        .ok()
        .filter(|s| !s.is_empty())
    else {
        return;
    };
    let out = env::var("STRSTAB_REAL_OUT").expect("STRSTAB_REAL_OUT is set");
    let timeout_secs = env::var("STRSTAB_TIMEOUT_SECS")
        .ok()
        .and_then(|s| s.parse().ok())
        .unwrap_or(20);
    let mut rows: Vec<String> = Vec::new();
    for line in fs::read_to_string(&manifest)
        .expect("manifest is readable")
        .lines()
    {
        let line = line.trim();
        if line.is_empty() {
            continue;
        }
        let mut f = line.split('\t');
        let label = f.next().expect("a manifest label");
        let path = f.next().expect("a manifest path");
        let declared = f.next().unwrap_or("");
        let class = f.next().unwrap_or("");
        match read_file(path) {
            Err(reason) => rows.push(format!(
                "{label}\trejected\t{declared}\t{class}\t{path}\t{reason}"
            )),
            Ok(system) => {
                let (verdict, detail) = match system {
                    Problem::Equations(system) => decide(&system, timeout_secs),
                    Problem::Letters(system) => {
                        let (budget, control) = control(timeout_secs);
                        match super::stab_letter::decide(&system, budget, &control) {
                            Ok(answer) => classify(&answer),
                            Err(error) => (format!("kernel-error:{error:?}"), String::new()),
                        }
                    }
                };
                rows.push(format!(
                    "{label}\t{verdict}\t{declared}\t{class}\t{path}\t{detail}"
                ));
            }
        }
    }
    fs::write(&out, rows.join("\n") + "\n").expect("the real-file output is writable");
    eprintln!("harness: wrote {} real-file rows to {out}", rows.len());
}

/// An SMT-LIB string literal from code points: `"\u{NN}..."`.
fn smt_str(cps: &[u32]) -> String {
    let body = cps
        .iter()
        .map(|c| format!("\\u{{{:x}}}", c))
        .collect::<Vec<_>>()
        .join("");
    format!("\"{body}\"")
}

/// The SMT-LIB text of one generated system. `names` are the variable names,
/// `eqs` are (lhs variable indices, rhs literal code points), and `mems` are
/// (variable index, positive, regex SMT-LIB text).
fn emit_smt(
    names: &[String],
    eqs: &[(Vec<usize>, Vec<u32>)],
    mems: &[(usize, bool, String)],
) -> String {
    let mut s = String::from("(set-logic QF_S)\n");
    for n in names {
        s.push_str(&format!("(declare-fun {n} () String)\n"));
    }
    for (lhs, rhs) in eqs {
        let lhs_term = if lhs.len() == 1 {
            names[lhs[0]].clone()
        } else {
            format!(
                "(str.++ {})",
                lhs.iter()
                    .map(|i| names[*i].as_str())
                    .collect::<Vec<_>>()
                    .join(" ")
            )
        };
        s.push_str(&format!("(assert (= {lhs_term} {}))\n", smt_str(rhs)));
    }
    for (v, positive, re) in mems {
        let body = format!("(str.in_re {} {re})", names[*v]);
        let atom = if *positive {
            body
        } else {
            format!("(not {body})")
        };
        s.push_str(&format!("(assert {atom})\n"));
    }
    s.push_str("(check-sat)\n");
    s
}

/// A SAT chain-free system: `x0..xk = c0^r0 c1^r1 ...` with each `xj` in
/// `{cj}*` over distinct letters; the witness is forced.
fn gen_sat(rng: &mut Rng) -> (String, String) {
    let k = 2usize + to_usize(rng.below(2)); // 2 or 3
    let mut cand = [0x61u32, 0x62, 0x63];
    for _ in 0..3 {
        let j = to_usize(rng.below(3));
        cand.swap(j, 2);
    }
    let letters = &cand[..k];
    let runs: Vec<usize> = (0..k).map(|_| 1 + to_usize(rng.below(4))).collect();
    let mut word: Vec<u32> = Vec::new();
    for j in 0..k {
        for _ in 0..runs[j] {
            word.push(letters[j]);
        }
    }
    let names: Vec<String> = (0..k).map(|j| format!("x{j}")).collect();
    let eqs = vec![((0..k).collect(), word)];
    let mems: Vec<(usize, bool, String)> = letters
        .iter()
        .enumerate()
        .map(|(j, c)| (j, true, format!("(re.* (str.to_re {}))", smt_str(&[*c]))))
        .collect();
    (emit_smt(&names, &eqs, &mems), "sat".to_string())
}

/// An UNSAT chain-free system: either a letter mismatch (`x0 x1 = b^p a b^q`
/// with x0 in {a}*, x1 in {b}*) or a non-square repeat (`x0 x0 = odd-word`).
fn gen_unsat(rng: &mut Rng) -> (String, String) {
    if rng.bit() {
        // Letter mismatch.
        let p = 1 + to_usize(rng.below(3)); // >= 1
        let q = to_usize(rng.below(4));
        let mut word = vec![0x62; p]; // b^p
        word.push(0x61); // a
        word.extend(vec![0x62; q]); // b^q
        let names = vec!["x0".to_string(), "x1".to_string()];
        let eqs = vec![(vec![0, 1], word)];
        let mems = vec![
            (0, true, format!("(re.* (str.to_re {}))", smt_str(&[0x61]))),
            (1, true, format!("(re.* (str.to_re {}))", smt_str(&[0x62]))),
        ];
        (emit_smt(&names, &eqs, &mems), "unsat".to_string())
    } else {
        // Non-square repeat: odd-length word over {a,b}.
        let len = 3 + 2 * to_usize(rng.below(3)); // 3,5,7
        let word: Vec<u32> = (0..len).map(|_| 0x61 + to_u32(rng.below(2))).collect();
        let names = vec!["x0".to_string()];
        let eqs = vec![(vec![0, 0], word)];
        // x0 may be any of {a,b}; the repeat is impossible for an odd word.
        let mems = vec![(
            0,
            true,
            format!(
                "(re.* (re.union (str.to_re {}) (str.to_re {})))",
                smt_str(&[0x61]),
                smt_str(&[0x62])
            ),
        )];
        (emit_smt(&names, &eqs, &mems), "unsat".to_string())
    }
}

/// Runs the generated-set driver, or skips when `STRSTAB_GEN_N` is unset.
#[test]
fn harness_generated() {
    let Some(n_str) = env::var("STRSTAB_GEN_N").ok().filter(|s| !s.is_empty()) else {
        return;
    };
    let n = n_str.parse::<usize>().expect("STRSTAB_GEN_N is an integer");
    let out = env::var("STRSTAB_GEN_OUT").expect("STRSTAB_GEN_OUT is set");
    let dir = env::var("STRSTAB_GEN_DIR").expect("STRSTAB_GEN_DIR is set");
    let seed = env::var("STRSTAB_GEN_SEED")
        .ok()
        .and_then(|s| s.parse().ok())
        .unwrap_or(20261014);
    let timeout_secs = env::var("STRSTAB_TIMEOUT_SECS")
        .ok()
        .and_then(|s| s.parse().ok())
        .unwrap_or(20);
    fs::create_dir_all(&dir).expect("the generated-SMT directory is writable");
    let mut rows: Vec<String> = Vec::new();
    for i in 0..n {
        let mut rng = Rng::new(seed ^ to_seed(i));
        let (smt, expected) = if rng.bit() {
            gen_sat(&mut rng)
        } else {
            gen_unsat(&mut rng)
        };
        let path = format!("{dir}/gen_{i:06}.smt2");
        fs::write(&path, &smt).expect("the generated SMT-LIB is writable");
        let system = read_text(&smt).unwrap_or_else(|e| panic!("gen {i}: {e}"));
        let (verdict, detail) = decide(&system, timeout_secs);
        rows.push(format!(
            "gen_{i:06}\t{verdict}\t{expected}\t{path}\t{detail}"
        ));
    }
    fs::write(&out, rows.join("\n") + "\n").expect("the generated output is writable");
    eprintln!("harness: wrote {n} generated rows to {out}");
}
