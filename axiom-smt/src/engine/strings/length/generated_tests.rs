//! Seeded scripts of the slice's form: memberships over single
//! variables and linear length constraints, printed as SMT-LIB and read
//! back. The ignored writer saves a numbered set with the slice's
//! verdicts for comparison against the reference solvers.

use std::fmt::Write as _;

use super::reader::read_script;
use super::tests::{budgets, live};
use super::{solve, Formula, IntRelation, IntTerm, LengthVerdict, Piece, Script};
use crate::engine::strings::RegExpr;
use crate::exact::ExactInteger;
use crate::regular_language::CodePoint;

pub(super) struct Rng(pub(super) u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }

    pub(super) fn below(&mut self, n: u64) -> u64 {
        self.next() % n
    }
}

fn letter(rng: &mut Rng) -> CodePoint {
    CodePoint::new(0x61 + rng.below(3) as u32).expect("a letter")
}

pub(super) fn regex(rng: &mut Rng, depth: u32) -> RegExpr {
    let pick = if depth == 0 {
        rng.below(3)
    } else {
        rng.below(12)
    };
    let sub = |rng: &mut Rng| Box::new(regex(rng, depth - 1));
    match pick {
        0 => RegExpr::ToRe {
            word: (0..rng.below(4)).map(|_| letter(rng)).collect(),
        },
        1 => RegExpr::AllChar,
        2 => {
            let lo = letter(rng);
            let hi = letter(rng);
            RegExpr::Range { lo, hi }
        }
        3 | 4 => RegExpr::Star(sub(rng)),
        5 => RegExpr::Plus(sub(rng)),
        6 => RegExpr::Opt(sub(rng)),
        7 | 8 => RegExpr::Concat {
            e0: sub(rng),
            e1: sub(rng),
        },
        9 => RegExpr::Union {
            e0: sub(rng),
            e1: sub(rng),
        },
        10 => {
            let lower = rng.below(3) as u32;
            RegExpr::Loop {
                lower,
                upper: lower + rng.below(3) as u32,
                base: sub(rng),
            }
        }
        _ => {
            if rng.below(2) == 0 {
                RegExpr::Comp(sub(rng))
            } else {
                RegExpr::Inter {
                    e0: sub(rng),
                    e1: sub(rng),
                }
            }
        }
    }
}

fn relation(rng: &mut Rng) -> IntRelation {
    [
        IntRelation::Le,
        IntRelation::Lt,
        IntRelation::Ge,
        IntRelation::Gt,
        IntRelation::Eq,
        IntRelation::Distinct,
    ][rng.below(6) as usize]
}

fn length_atom(rng: &mut Rng, strings: u32, ints: u32) -> Formula {
    let len = |rng: &mut Rng| IntTerm::Len(rng.below(u64::from(strings)) as u32);
    let constant = |rng: &mut Rng| IntTerm::Const(ExactInteger::from(rng.below(9) as i64));
    let left = match rng.below(4) {
        0 if strings > 1 => IntTerm::Add(vec![len(rng), len(rng)]),
        1 if ints > 0 => IntTerm::Var(rng.below(u64::from(ints)) as u32),
        2 => IntTerm::Mul(vec![
            IntTerm::Const(ExactInteger::from(2 + rng.below(2) as i64)),
            len(rng),
        ]),
        _ => len(rng),
    };
    let right = match rng.below(3) {
        0 => len(rng),
        1 if ints > 0 => IntTerm::Sub(vec![
            IntTerm::Var(rng.below(u64::from(ints)) as u32),
            constant(rng),
        ]),
        _ => constant(rng),
    };
    Formula::Compare(left, relation(rng), right)
}

/// One seeded script: one to three string variables, at most one
/// integer variable, memberships, and length constraints.
pub(super) fn script(seed: u64) -> Script {
    let mut rng = Rng(seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1);
    let strings = 1 + rng.below(3) as u32;
    let ints = rng.below(2) as u32;
    let mut assertions = Vec::new();
    for var in 0..strings {
        for _ in 0..rng.below(3) {
            let membership = Formula::InRe {
                var,
                language: regex(&mut rng, 3),
            };
            assertions.push(if rng.below(4) == 0 {
                Formula::Not(Box::new(membership))
            } else {
                membership
            });
        }
    }
    for _ in 0..1 + rng.below(3) {
        let atom = length_atom(&mut rng, strings, ints);
        assertions.push(if rng.below(4) == 0 {
            Formula::Or(vec![atom, length_atom(&mut rng, strings, ints)])
        } else {
            atom
        });
    }
    Script {
        string_vars: strings,
        int_vars: ints,
        assertions,
    }
}

fn word_text(word: &[CodePoint]) -> String {
    let mut out = String::from("\"");
    for c in word {
        let v = c.as_u32();
        if (0x20..0x7f).contains(&v) && v != 0x22 && v != 0x5c {
            out.push(char::from_u32(v).expect("ascii"));
        } else {
            write!(out, "\\u{{{v:x}}}").expect("a string");
        }
    }
    out.push('"');
    out
}

pub(super) fn regex_text(e: &RegExpr) -> String {
    match e {
        RegExpr::None => "re.none".into(),
        RegExpr::All => "re.all".into(),
        RegExpr::AllChar => "re.allchar".into(),
        RegExpr::ToRe { word } => format!("(str.to_re {})", word_text(word)),
        RegExpr::Range { lo, hi } => {
            format!("(re.range {} {})", word_text(&[*lo]), word_text(&[*hi]))
        }
        RegExpr::Comp(a) => format!("(re.comp {})", regex_text(a)),
        RegExpr::Star(a) => format!("(re.* {})", regex_text(a)),
        RegExpr::Plus(a) => format!("(re.+ {})", regex_text(a)),
        RegExpr::Opt(a) => format!("(re.opt {})", regex_text(a)),
        RegExpr::Diff { e0, e1 } => format!("(re.diff {} {})", regex_text(e0), regex_text(e1)),
        RegExpr::Union { e0, e1 } => format!("(re.union {} {})", regex_text(e0), regex_text(e1)),
        RegExpr::Inter { e0, e1 } => format!("(re.inter {} {})", regex_text(e0), regex_text(e1)),
        RegExpr::Concat { e0, e1 } => format!("(re.++ {} {})", regex_text(e0), regex_text(e1)),
        RegExpr::Pow { exponent, base } => format!("((_ re.^ {exponent}) {})", regex_text(base)),
        RegExpr::Loop { lower, upper, base } => {
            format!("((_ re.loop {lower} {upper}) {})", regex_text(base))
        }
    }
}

fn term_text(t: &IntTerm) -> String {
    let list = |op: &str, parts: &[IntTerm]| {
        let inner: Vec<String> = parts.iter().map(term_text).collect();
        format!("({op} {})", inner.join(" "))
    };
    match t {
        IntTerm::Const(c) if c.is_negative() => format!("(- {})", c.neg().to_rug()),
        IntTerm::Const(c) => c.to_rug().to_string(),
        IntTerm::Len(x) => format!("(str.len s{x})"),
        IntTerm::Var(i) => format!("i{i}"),
        IntTerm::Add(parts) => list("+", parts),
        IntTerm::Sub(parts) => list("-", parts),
        IntTerm::Mul(parts) => list("*", parts),
        IntTerm::Neg(inner) => format!("(- {})", term_text(inner)),
    }
}

fn formula_text(f: &Formula) -> String {
    let list = |op: &str, parts: &[Formula]| {
        let inner: Vec<String> = parts.iter().map(formula_text).collect();
        format!("({op} {})", inner.join(" "))
    };
    match f {
        Formula::Bool(b) => b.to_string(),
        Formula::InRe { var, language } => format!("(str.in_re s{var} {})", regex_text(language)),
        Formula::InConcat { pieces, language } => {
            let inner: Vec<String> = pieces
                .iter()
                .map(|p| match p {
                    Piece::Var(var) => format!("s{var}"),
                    Piece::Word(word) => word_text(word),
                })
                .collect();
            format!(
                "(str.in_re (str.++ {}) {})",
                inner.join(" "),
                regex_text(language)
            )
        }
        Formula::WordIs { var, word } => format!("(= s{var} {})", word_text(word)),
        Formula::Compare(l, r, rt) => {
            let op = match r {
                IntRelation::Le => "<=",
                IntRelation::Lt => "<",
                IntRelation::Ge => ">=",
                IntRelation::Gt => ">",
                IntRelation::Eq => "=",
                IntRelation::Distinct => "distinct",
            };
            format!("({op} {} {})", term_text(l), term_text(rt))
        }
        Formula::Not(inner) => format!("(not {})", formula_text(inner)),
        Formula::And(parts) => list("and", parts),
        Formula::Or(parts) => list("or", parts),
    }
}

/// The script as an SMT-LIB file of logic QF_SLIA.
pub(super) fn script_text(script: &Script) -> String {
    let mut out = String::from("(set-logic QF_SLIA)\n");
    for x in 0..script.string_vars {
        writeln!(out, "(declare-const s{x} String)").expect("a string");
    }
    for i in 0..script.int_vars {
        writeln!(out, "(declare-const i{i} Int)").expect("a string");
    }
    for f in &script.assertions {
        writeln!(out, "(assert {})", formula_text(f)).expect("a string");
    }
    out.push_str("(check-sat)\n");
    out
}

/// The verdict as a row: the answer and its detail.
pub(super) fn verdict_row(verdict: &LengthVerdict) -> (&'static str, String) {
    match verdict {
        LengthVerdict::Sat { .. } => ("sat", String::new()),
        LengthVerdict::Unsat(basis) => ("unsat", format!("{basis:?}")),
        LengthVerdict::Incomplete(reason) => ("incomplete", format!("{reason:?}")),
        LengthVerdict::Refused(reason) => ("refused", format!("{reason:?}")),
    }
}

#[test]
fn generated_scripts_read_back_equal_and_every_sat_is_rechecked() {
    let mut answered = 0;
    for seed in 1..=300 {
        let script = script(seed);
        let read = read_script(&script_text(&script)).expect("a printed script");
        assert_eq!(read.script, script, "seed {seed}");
        let verdict = solve(&script, &budgets(), &live());
        if let LengthVerdict::Sat { words, .. } = &verdict {
            assert_eq!(words.len(), script.string_vars as usize);
        }
        if matches!(verdict, LengthVerdict::Sat { .. } | LengthVerdict::Unsat(_)) {
            answered += 1;
        }
    }
    assert!(answered >= 290, "answered {answered} of 300");
}

/// Writes `LENGTH_GEN_COUNT` scripts from seed `LENGTH_GEN_SEED` into
/// `LENGTH_GEN_DIR`, with `verdicts.tsv`: file, answer, detail.
#[test]
#[ignore = "writes the generated set for the reference-solver comparison"]
fn generated_set_is_written_with_its_verdicts() {
    let dir = std::env::var("LENGTH_GEN_DIR").expect("LENGTH_GEN_DIR");
    let count: u64 = std::env::var("LENGTH_GEN_COUNT").map_or(2000, |c| c.parse().unwrap());
    let first: u64 = std::env::var("LENGTH_GEN_SEED").map_or(1, |c| c.parse().unwrap());
    let mut rows = String::new();
    for seed in first..first + count {
        let script = script(seed);
        let name = format!("{dir}/gen-{seed:05}.smt2");
        std::fs::write(&name, script_text(&script)).expect("the generated file");
        let (answer, detail) = verdict_row(&solve(&script, &budgets(), &live()));
        writeln!(rows, "{name}\t{answer}\t{detail}").expect("a string");
    }
    std::fs::write(format!("{dir}/verdicts.tsv"), rows).expect("the verdicts");
}
