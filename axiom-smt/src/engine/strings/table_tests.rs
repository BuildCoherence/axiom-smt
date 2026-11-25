//! The two-solver reference table, row by row. For every agreed row the
//! kernel's verdict equals the expected one, every witness is re-checked
//! against each constraint's own automaton through the library, and every
//! empty core is reported with its quality. Disagreed and no-answer rows are
//! counted, never repaired in the table.

use std::fs;
use std::path::Path;

use crate::check_control::CheckControl;
use crate::engine::nfa::operations::membership;
use crate::engine::nfa::provenance::Provenanced;
use crate::engine::nfa::NfaBudget;
use crate::engine::strings::{
    decide, Builder, Constraint, ConstraintKind, CoreQuality, RegExpr, Verdict,
};
use crate::query::CheckLimits;
use crate::regular_language::CodePoint;

const FIXTURE: &str = "tests/fixtures/strings-membership/reference-vectors.tsv";
/// Names the directory the witness and core listings are written to; unset, nothing is written.
const LOG_DIR_VARIABLE: &str = "STRING_TABLE_LOG_DIR";

const TEST_STATES: u32 = 4_000_000;

fn test_budget() -> NfaBudget {
    NfaBudget::new(TEST_STATES, 16_000_000, 4_000_000_000)
}

fn live() -> CheckControl {
    CheckControl::new(&CheckLimits::default())
}

#[derive(Clone, Copy, Debug, PartialEq)]
enum Expected {
    Sat,
    Unsat,
    KeptApart,
}

struct Row {
    id: String,
    constraints: String,
    expected: Expected,
}

fn load_rows() -> Vec<Row> {
    let text = fs::read_to_string(FIXTURE)
        .expect("the strings-membership table is tracked in the repository");
    let mut lines = text.lines();
    let colheader = loop {
        let line = lines.next().expect("the table has a header");
        if !line.starts_with('#') {
            break line;
        }
    };
    assert_eq!(
        colheader, "id\tconstraints\texpected\tcvc5\tz3",
        "the column-name row is fixed"
    );
    let mut rows = Vec::new();
    for line in lines {
        if line.is_empty() {
            continue;
        }
        let mut cols = line.split('\t');
        let id = cols.next().expect("id").to_owned();
        let constraints = cols.next().expect("constraints").to_owned();
        let expected = cols.next().expect("expected");
        let _cvc5 = cols.next().expect("cvc5");
        let _z3 = cols.next().expect("z3");
        assert_eq!(
            cols.next(),
            None,
            "a row has exactly five columns: {line:?}"
        );
        let expected = match expected {
            "sat" => Expected::Sat,
            "unsat" => Expected::Unsat,
            "" => Expected::KeptApart,
            other => panic!("an expected cell is not sat/unsat/blank: {other:?}"),
        };
        rows.push(Row {
            id,
            constraints,
            expected,
        });
    }
    rows
}

// --- The compact constraint-set DSL -----------------------------------------
// One line per row: constraints separated by ';'. Every node is `name(args)`:
// in(expr) notin(expr) eq([..]) neq([..]); exprs none() all() allchar()
// tore([..]) range(lo,hi) concat/union/inter/diff(expr,expr)
// star/plus/opt/comp(expr) pow(n,expr) loop(lo,hi,expr); a word is [cp,cp].

enum Arg {
    Int(u32),
    Word(Vec<CodePoint>),
    Expr(RegExpr),
}

struct Parser<'a> {
    s: &'a str,
    i: usize,
}

impl<'a> Parser<'a> {
    fn peek(&self) -> Option<char> {
        self.s[self.i..].chars().next()
    }

    fn next(&mut self) {
        self.i += 1;
    }

    fn expect(&mut self, expected: char) {
        assert_eq!(
            self.peek(),
            Some(expected),
            "expected {expected:?} at {}",
            self.i
        );
        self.next();
    }

    fn ident(&mut self) -> String {
        let start = self.i;
        while matches!(self.peek(), Some(c) if c.is_ascii_alphabetic()) {
            self.next();
        }
        assert!(self.i > start, "expected an identifier at {}", self.i);
        self.s[start..self.i].to_owned()
    }

    fn number(&mut self) -> u32 {
        let start = self.i;
        while matches!(self.peek(), Some(c) if c.is_ascii_digit()) {
            self.next();
        }
        assert!(self.i > start, "expected a number at {}", self.i);
        self.s[start..self.i].parse().expect("a number")
    }

    fn word(&mut self) -> Vec<CodePoint> {
        self.expect('[');
        let mut out = Vec::new();
        if self.peek() == Some(']') {
            self.next();
            return out;
        }
        loop {
            out.push(CodePoint::new(self.number()).expect("a code point in the alphabet"));
            match self.peek() {
                Some(',') => self.next(),
                Some(']') => {
                    self.next();
                    break;
                }
                _ => panic!("a word has no terminator at {}", self.i),
            }
        }
        out
    }

    fn arg(&mut self) -> Arg {
        match self.peek() {
            Some('[') => Arg::Word(self.word()),
            Some(c) if c.is_ascii_digit() => Arg::Int(self.number()),
            Some(c) if c.is_ascii_alphabetic() => Arg::Expr(self.expr()),
            _ => panic!("a bad argument at {}", self.i),
        }
    }

    fn body(&mut self) -> Vec<Arg> {
        self.expect('(');
        let mut args = Vec::new();
        if self.peek() == Some(')') {
            self.next();
            return args;
        }
        loop {
            args.push(self.arg());
            match self.peek() {
                Some(',') => self.next(),
                Some(')') => {
                    self.next();
                    break;
                }
                _ => panic!("a paren has no terminator at {}", self.i),
            }
        }
        args
    }

    fn expr(&mut self) -> RegExpr {
        let name = self.ident();
        let args = self.body();
        build_expr(&name, args)
    }

    fn constraint(&mut self, index: u32) -> Constraint {
        let name = self.ident();
        let args = self.body();
        build_constraint(&name, index, args)
    }
}

fn expr_at(args: &[Arg], i: usize) -> RegExpr {
    match &args[i] {
        Arg::Expr(e) => e.clone(),
        _ => panic!("an expression is missing at argument {i}"),
    }
}

fn word_at(args: &[Arg], i: usize) -> Vec<CodePoint> {
    match &args[i] {
        Arg::Word(w) => w.clone(),
        _ => panic!("a word is missing at argument {i}"),
    }
}

fn number_at(args: &[Arg], i: usize) -> u32 {
    match &args[i] {
        Arg::Int(n) => *n,
        _ => panic!("a number is missing at argument {i}"),
    }
}

fn build_expr(name: &str, args: Vec<Arg>) -> RegExpr {
    let cp = |raw: u32| CodePoint::new(raw).expect("a code point in the alphabet");
    match name {
        "none" => RegExpr::None,
        "all" => RegExpr::All,
        "allchar" => RegExpr::AllChar,
        "tore" => RegExpr::ToRe {
            word: word_at(&args, 0),
        },
        "range" => RegExpr::Range {
            lo: cp(number_at(&args, 0)),
            hi: cp(number_at(&args, 1)),
        },
        "concat" => RegExpr::Concat {
            e0: Box::new(expr_at(&args, 0)),
            e1: Box::new(expr_at(&args, 1)),
        },
        "union" => RegExpr::Union {
            e0: Box::new(expr_at(&args, 0)),
            e1: Box::new(expr_at(&args, 1)),
        },
        "inter" => RegExpr::Inter {
            e0: Box::new(expr_at(&args, 0)),
            e1: Box::new(expr_at(&args, 1)),
        },
        "diff" => RegExpr::Diff {
            e0: Box::new(expr_at(&args, 0)),
            e1: Box::new(expr_at(&args, 1)),
        },
        "star" => RegExpr::Star(Box::new(expr_at(&args, 0))),
        "plus" => RegExpr::Plus(Box::new(expr_at(&args, 0))),
        "opt" => RegExpr::Opt(Box::new(expr_at(&args, 0))),
        "comp" => RegExpr::Comp(Box::new(expr_at(&args, 0))),
        "pow" => RegExpr::Pow {
            exponent: number_at(&args, 0),
            base: Box::new(expr_at(&args, 1)),
        },
        "loop" => RegExpr::Loop {
            lower: number_at(&args, 0),
            upper: number_at(&args, 1),
            base: Box::new(expr_at(&args, 2)),
        },
        other => panic!("an unknown expression operator {other:?}"),
    }
}

fn build_constraint(name: &str, index: u32, args: Vec<Arg>) -> Constraint {
    let kind = match name {
        "in" => ConstraintKind::In {
            expr: Box::new(expr_at(&args, 0)),
        },
        "notin" => ConstraintKind::NotIn {
            expr: Box::new(expr_at(&args, 0)),
        },
        "eq" => ConstraintKind::Equal {
            word: word_at(&args, 0),
        },
        "neq" => ConstraintKind::NotEqual {
            word: word_at(&args, 0),
        },
        other => panic!("an unknown constraint operator {other:?}"),
    };
    Constraint { index, kind }
}

pub(crate) fn parse_dsl(dsl: &str) -> Vec<Constraint> {
    let mut p = Parser { s: dsl, i: 0 };
    let mut out = Vec::new();
    loop {
        if p.peek().is_none() {
            break;
        }
        out.push(p.constraint(out.len() as u32));
        match p.peek() {
            Some(';') => p.next(),
            None => {}
            other => panic!("a bad constraint separator {other:?}"),
        }
    }
    out
}

// --- Independent re-check through the library -------------------------------

fn own_automaton(expr: &RegExpr, budget: NfaBudget) -> Provenanced {
    let mut builder = Builder::new(budget);
    builder
        .build(expr, &CheckControl::new(&CheckLimits::default()))
        .expect("an automaton builds under the test budget")
}

/// Asserts one word satisfies every constraint, each against its own
/// automaton built independently of the product.
fn recheck_all(constraints: &[Constraint], word: &[CodePoint]) {
    let budget = test_budget();
    let control = live();
    for constraint in constraints {
        match &constraint.kind {
            ConstraintKind::In { expr } => {
                let automaton = own_automaton(expr, budget);
                assert!(
                    membership(automaton.nfa(), word, &budget, &control)
                        .expect("membership under the test budget"),
                    "a re-checked witness is not in its own In automaton"
                );
            }
            ConstraintKind::NotIn { expr } => {
                let automaton = own_automaton(expr, budget);
                assert!(
                    !membership(automaton.nfa(), word, &budget, &control)
                        .expect("membership under the test budget"),
                    "a re-checked witness is in its own NotIn automaton"
                );
            }
            ConstraintKind::Equal { word: other } => {
                assert_eq!(
                    word,
                    other.as_slice(),
                    "a re-checked witness is not the equality word"
                )
            }
            ConstraintKind::NotEqual { word: other } => {
                assert_ne!(
                    word,
                    other.as_slice(),
                    "a re-checked witness equals a NotEqual word"
                )
            }
        }
    }
}

fn word_field(word: &[CodePoint]) -> String {
    let body: Vec<String> = word.iter().map(|c| c.as_u32().to_string()).collect();
    format!("[{}]", body.join(","))
}

fn core_field(core: &[u32]) -> String {
    format!(
        "[{}]",
        core.iter()
            .map(|i| i.to_string())
            .collect::<Vec<_>>()
            .join(",")
    )
}

fn kernel_decide(constraints: &[Constraint], row: &Row) -> Verdict {
    match decide(constraints, test_budget(), &live()) {
        Ok(v) => v,
        Err(e) => panic!("row {}: the kernel raised an internal error {e:?}", row.id),
    }
}

#[test]
fn every_agreed_row_matches_the_kernel_and_witnesses_are_rechecked() {
    let rows = load_rows();
    let mut sat = 0usize;
    let mut unsat = 0usize;
    let mut kept_apart = 0usize;
    let mut incomplete_rows: Vec<String> = Vec::new();
    let mut witnesses = 0usize;
    let mut rechecked = 0usize;
    let mut cores = 0usize;
    let mut minimal = 0usize;
    let mut reduced = 0usize;
    let mut whole = 0usize;
    let mut partly_reduced = 0usize;
    let mut witness_file = String::new();
    let mut core_file = String::new();

    for row in &rows {
        let constraints = parse_dsl(&row.constraints);
        let verdict = kernel_decide(&constraints, row);
        match row.expected {
            Expected::KeptApart => kept_apart += 1,
            Expected::Sat => match verdict {
                Verdict::Witness(witness) => {
                    sat += 1;
                    recheck_all(&constraints, &witness);
                    witnesses += 1;
                    rechecked += 1;
                    witness_file.push_str(&format!(
                        "{}\t{}\t{}\n",
                        row.id,
                        row.constraints,
                        word_field(&witness)
                    ));
                }
                Verdict::Incomplete { .. } => incomplete_rows.push(row.id.clone()),
                other => panic!("row {}: expected sat, got {other:?}", row.id),
            },
            Expected::Unsat => match verdict {
                Verdict::Empty { core, quality } => {
                    unsat += 1;
                    cores += 1;
                    match quality {
                        CoreQuality::Minimal => minimal += 1,
                        CoreQuality::Reduced => reduced += 1,
                        CoreQuality::PartlyReduced => partly_reduced += 1,
                        CoreQuality::Whole => whole += 1,
                    }
                    core_file.push_str(&format!(
                        "{}\t{}\t{}\n",
                        row.id,
                        row.constraints,
                        core_field(&core)
                    ));
                }
                Verdict::Witness(_) => panic!("row {}: expected unsat, got a witness", row.id),
                Verdict::Incomplete { .. } => incomplete_rows.push(row.id.clone()),
                Verdict::Stopped => panic!("row {}: the control stopped", row.id),
            },
        }
    }

    if let Some(dir) = std::env::var_os(LOG_DIR_VARIABLE) {
        let dir = Path::new(&dir);
        fs::create_dir_all(dir).expect("the logs directory is writable");
        fs::write(dir.join("witnesses.tsv"), witness_file).expect("the witness file is written");
        fs::write(dir.join("cores.tsv"), core_file).expect("the core file is written");
    }

    assert!(
        incomplete_rows.is_empty(),
        "incomplete rows under the test budget: {incomplete_rows:?}"
    );
    eprintln!(
        "strings-membership table: agreed sat {sat}, unsat {unsat}, kept-apart {kept_apart}; \
         witnesses {witnesses} (re-checked {rechecked}); cores {cores} (minimal {minimal}, \
         reduced {reduced}, partly-reduced {partly_reduced}, whole {whole})"
    );
}
