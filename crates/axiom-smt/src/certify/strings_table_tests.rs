//! Every ground row of the reference table is re-derived by the kernels and
//! compared to the table's independently computed expectation. The table pins
//! the generator and the solver versions in its header; a row count below the
//! header's, a malformed row, or an unknown operation fails the test.

use std::collections::HashMap;
use std::fs;

use crate::check_control::CheckControl;
use crate::exact::ExactInteger;
use crate::query::CheckLimits;

use super::strings::{
    at, concat, contains, from_code, from_int, indexof, is_digit, le, length, lt, prefixof,
    replace, replace_all, substr, suffixof, to_code, to_int, Word, WordBudget,
};

/// A ground value: a word, an exact integer, or a proposition.
#[derive(Debug, PartialEq, Eq)]
enum V {
    Word(Vec<u32>),
    Int(ExactInteger),
    Bool(bool),
}

fn live() -> CheckControl {
    CheckControl::new(&CheckLimits::default())
}

/// Parse one token: `[...]` is a word, `true`/`false` a proposition, else an
/// exact integer (decimal, possibly beyond any machine word).
fn parse_value(tok: &str) -> V {
    if tok.starts_with('[') {
        let body = &tok[1..tok.len() - 1];
        if body.is_empty() {
            return V::Word(Vec::new());
        }
        let pts: Vec<u32> = body
            .split(',')
            .map(|s| s.parse::<u32>().expect("a decimal code point"))
            .collect();
        V::Word(pts)
    } else if tok == "true" {
        V::Bool(true)
    } else if tok == "false" {
        V::Bool(false)
    } else {
        V::Int(ExactInteger::parse(tok).expect("a decimal integer"))
    }
}

fn parse_args(args: &str) -> Vec<V> {
    args.split_whitespace().map(parse_value).collect()
}

fn word_at(args: &[V], i: usize) -> Word {
    match &args[i] {
        V::Word(pts) => Word::from(pts.as_slice()),
        other => panic!("argument {i} must be a word, found {other:?}"),
    }
}

fn int_at(args: &[V], i: usize) -> ExactInteger {
    match &args[i] {
        V::Int(n) => n.clone(),
        other => panic!("argument {i} must be an integer, found {other:?}"),
    }
}

/// Evaluate one operation on its ground arguments with the unbounded kernel.
fn eval(op: &str, args: &[V]) -> V {
    let budget = WordBudget::new(usize::MAX);
    let c = live();
    match op {
        "++" => V::Word(
            concat(&word_at(args, 0), &word_at(args, 1), &budget, &c)
                .expect("fits")
                .points()
                .to_vec(),
        ),
        "len" => V::Int(length(&word_at(args, 0), &c).expect("fits")),
        "at" => V::Word(
            at(&word_at(args, 0), &int_at(args, 1), &budget, &c)
                .expect("fits")
                .points()
                .to_vec(),
        ),
        "substr" => V::Word(
            substr(
                &word_at(args, 0),
                &int_at(args, 1),
                &int_at(args, 2),
                &budget,
                &c,
            )
            .expect("fits")
            .points()
            .to_vec(),
        ),
        "indexof" => V::Int(
            indexof(&word_at(args, 0), &word_at(args, 1), &int_at(args, 2), &c).expect("fits"),
        ),
        "contains" => V::Bool(contains(&word_at(args, 0), &word_at(args, 1), &c).expect("fits")),
        "prefixof" => V::Bool(prefixof(&word_at(args, 0), &word_at(args, 1), &c).expect("fits")),
        "suffixof" => V::Bool(suffixof(&word_at(args, 0), &word_at(args, 1), &c).expect("fits")),
        "<" => V::Bool(lt(&word_at(args, 0), &word_at(args, 1), &c).expect("fits")),
        "<=" => V::Bool(le(&word_at(args, 0), &word_at(args, 1), &c).expect("fits")),
        "replace" => V::Word(
            replace(
                &word_at(args, 0),
                &word_at(args, 1),
                &word_at(args, 2),
                &budget,
                &c,
            )
            .expect("fits")
            .points()
            .to_vec(),
        ),
        "replace_all" => V::Word(
            replace_all(
                &word_at(args, 0),
                &word_at(args, 1),
                &word_at(args, 2),
                &budget,
                &c,
            )
            .expect("fits")
            .points()
            .to_vec(),
        ),
        "is_digit" => V::Bool(is_digit(&word_at(args, 0), &c).expect("fits")),
        "to_int" => V::Int(to_int(&word_at(args, 0), &c).expect("fits")),
        "from_int" => V::Word(
            from_int(&int_at(args, 0), &budget, &c)
                .expect("fits")
                .points()
                .to_vec(),
        ),
        "to_code" => V::Int(to_code(&word_at(args, 0), &c).expect("fits")),
        "from_code" => V::Word(
            from_code(&int_at(args, 0), &budget, &c)
                .expect("fits")
                .points()
                .to_vec(),
        ),
        other => panic!("unknown operation: {other:?}"),
    }
}

/// The column layout a data row must fill, keyed by operation.
fn arity(op: &str) -> usize {
    match op {
        "len" | "to_int" | "to_code" | "from_int" | "from_code" | "is_digit" => 1,
        "++" | "contains" | "prefixof" | "suffixof" | "<" | "<=" | "at" => 2,
        "substr" | "indexof" | "replace" | "replace_all" => 3,
        _ => panic!("unknown operation: {op:?}"),
    }
}

#[test]
fn every_table_row_confirms_by_the_kernels() {
    let path = concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/tests/fixtures/strings/string_reference_vectors.tsv"
    );
    let text = fs::read_to_string(path)
        .unwrap_or_else(|e| panic!("cannot read the reference table at {path}: {e}"));
    let mut declared_rows: Option<usize> = None;
    let mut header: HashMap<String, String> = HashMap::new();
    let mut data: Vec<String> = Vec::new();
    for (no, line) in text.lines().enumerate() {
        let line = line.trim_end_matches('\r');
        if line.starts_with('#') {
            let mut parts = line.strip_prefix('#').unwrap().trim_start().splitn(2, ' ');
            let key = parts.next().unwrap_or("");
            let val = parts.next().unwrap_or("");
            header.insert(key.to_string(), val.to_string());
            if key == "rows" {
                declared_rows = Some(val.parse::<usize>().expect("the rows header is a count"));
            }
        } else if line.trim().is_empty() {
        } else if line.starts_with("op\t") {
            // The data column header.
        } else {
            let fields: Vec<&str> = line.split('\t').collect();
            if fields.len() != 5 {
                panic!(
                    "malformed row {} of {}: expected 5 tab-separated columns, found {}",
                    no + 1,
                    path,
                    fields.len()
                );
            }
            data.push(line.to_string());
        }
    }

    let declared = declared_rows.expect("the header must declare the row count");
    assert!(
        data.len() >= declared,
        "row count {} is below the header's declared {}",
        data.len(),
        declared
    );
    // The header must pin the generator and both solvers.
    for key in [
        "tool_sha256",
        "seed",
        "cvc5_version",
        "z3_version",
        "arg_format",
    ] {
        assert!(header.contains_key(key), "the header is missing {key:?}");
    }

    let mut confirmed = 0usize;
    for (idx, row) in data.iter().enumerate() {
        let fields: Vec<&str> = row.split('\t').collect();
        let (op, args_s, expected_s, _, _) =
            (fields[0], fields[1], fields[2], fields[3], fields[4]);
        let args = parse_args(args_s);
        assert_eq!(
            args.len(),
            arity(op),
            "row {} (op {op:?}) has {} arguments, expected {}",
            idx + 1,
            args.len(),
            arity(op)
        );
        let expected = parse_value(expected_s);
        let got = eval(op, &args);
        assert_eq!(
            got,
            expected,
            "row {} disagrees: op {op:?}, args {args_s:?}, table {expected:?}, kernels {got:?}",
            idx + 1
        );
        confirmed += 1;
    }

    assert_eq!(confirmed, data.len());
    // Keep the confirmed count visible in the failure-free path.
    let _ = declared;
}
