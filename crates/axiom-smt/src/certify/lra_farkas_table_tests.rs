//! Two-solver table: the fixture records, for each certificate, the tool's expected
//! verdict and the two solvers' answers. This test checks the kernel agrees with the
//! tool on every row, that every valid row was confirmed unsat by both solvers, and that
//! the header's counts match the fixture.

use std::collections::BTreeMap;

use super::*;
use crate::check_control::CheckControl;
use crate::query::CheckLimits;

const FIXTURE: &str = concat!(
    env!("CARGO_MANIFEST_DIR"),
    "/tests/fixtures/lra/farkas-vectors.tsv"
);

fn rat(s: &str) -> ExactRational {
    ExactRational::parse(s).unwrap()
}

fn parse_rows(s: &str) -> Vec<LraRow> {
    if s.is_empty() {
        return Vec::new();
    }
    s.split('|')
        .map(|cell| {
            let (slack, terms) = cell.split_once('=').unwrap();
            let slack: u32 = slack.parse().unwrap();
            let terms = if terms.is_empty() {
                Vec::new()
            } else {
                terms
                    .split(';')
                    .map(|t| {
                        let (v, c) = t.split_once(':').unwrap();
                        LraRowTerm {
                            variable: v.parse().unwrap(),
                            coefficient: rat(c),
                        }
                    })
                    .collect()
            };
            LraRow { slack, terms }
        })
        .collect()
}

fn parse_bounds(s: &str) -> Vec<LraBound> {
    if s.is_empty() {
        return Vec::new();
    }
    s.split('|')
        .map(|cell| {
            let mut parts = cell.split(':');
            let tag: u32 = parts.next().unwrap().parse().unwrap();
            let variable: u32 = parts.next().unwrap().parse().unwrap();
            let side = match parts.next().unwrap() {
                "U" => LraSide::Upper,
                "L" => LraSide::Lower,
                _ => panic!("bad side in {cell}"),
            };
            let value = rat(parts.next().unwrap());
            let strict = parts.next().unwrap() == "1";
            LraBound {
                tag,
                variable,
                side,
                value,
                strict,
            }
        })
        .collect()
}

fn parse_conflict(s: &str) -> Vec<LraPremise> {
    if s.is_empty() {
        return Vec::new();
    }
    s.split('|')
        .map(|cell| {
            let (t, m) = cell.split_once(':').unwrap();
            LraPremise {
                tag: t.parse().unwrap(),
                multiplier: rat(m),
            }
        })
        .collect()
}

fn refusal_name(refusal: &LraFarkasRefusal) -> &str {
    match refusal {
        LraFarkasRefusal::EmptyConflict => "empty_conflict",
        LraFarkasRefusal::NonPositiveMultiplier { .. } => "non_positive_multiplier",
        LraFarkasRefusal::UnknownTag { .. } => "unknown_tag",
        LraFarkasRefusal::AmbiguousTag { .. } => "ambiguous_tag",
        LraFarkasRefusal::DuplicateTag { .. } => "duplicate_tag",
        LraFarkasRefusal::DuplicateSlack { .. } => "duplicate_slack",
        LraFarkasRefusal::SlackInRow { .. } => "slack_in_row",
        LraFarkasRefusal::ResidualCoefficient { .. } => "residual_coefficient",
        LraFarkasRefusal::RightSidePositive { .. } => "right_side_positive",
        LraFarkasRefusal::RightSideZeroNoStrict => "right_side_zero_no_strict",
    }
}

fn load() -> (BTreeMap<String, i64>, Vec<Vec<String>>) {
    let text = std::fs::read_to_string(FIXTURE).unwrap();
    let mut meta: BTreeMap<String, i64> = BTreeMap::new();
    let mut rows: Vec<Vec<String>> = Vec::new();
    for line in text.lines() {
        if let Some(hash) = line.strip_prefix('#') {
            let parts: Vec<&str> = hash.split_whitespace().collect();
            if parts.len() >= 2 && parts[0] == "rows" {
                meta.insert("rows".to_string(), parts[1].parse().unwrap());
            } else if parts.len() >= 3 && parts[0] == "family" {
                meta.insert(parts[1].to_string(), parts[2].parse().unwrap());
            }
            continue;
        }
        if line.is_empty() {
            continue;
        }
        let cells: Vec<String> = line.split('\t').map(str::to_string).collect();
        if cells
            == vec![
                "family", "rows", "bounds", "conflict", "expected", "reason", "cvc5", "z3",
            ]
        {
            continue;
        }
        rows.push(cells);
    }
    (meta, rows)
}

fn control() -> CheckControl {
    CheckControl::new(&CheckLimits::default())
}

#[test]
fn table_header_counts_match_the_fixture() {
    let (meta, rows) = load();
    let total = meta
        .get("rows")
        .copied()
        .expect("the header declares a row count");
    assert_eq!(
        total as usize,
        rows.len(),
        "header row count != actual rows"
    );
    let mut fam: BTreeMap<String, i64> = BTreeMap::new();
    for row in &rows {
        *fam.entry(row[0].clone()).or_insert(0) += 1;
    }
    for (name, count) in &fam {
        assert_eq!(
            meta.get(name).copied().unwrap_or(-1),
            *count,
            "header family {name} count != actual"
        );
    }
    assert_eq!(rows.len(), 1630, "the fixture holds 1630 rows");
}

#[test]
fn table_kernel_agrees_with_the_tool_on_every_row() {
    let (_meta, rows) = load();
    let mut accepted = 0usize;
    let mut refused = 0usize;
    let mut altered_still_unsat = 0usize;
    for row in &rows {
        let family = row[0].as_str();
        let outcome = super::check(
            &parse_rows(&row[1]),
            &parse_bounds(&row[2]),
            &parse_conflict(&row[3]),
            &control(),
            usize::MAX,
        );
        match row[4].as_str() {
            "accepted" => {
                assert!(
                    matches!(outcome, LraFarkasOutcome::Accepted),
                    "row {family} expected accepted, got {outcome:?}"
                );
                accepted += 1;
            }
            "refused" => {
                let LraFarkasOutcome::Refused(ref refu) = outcome else {
                    panic!("row {family} expected refused, got {outcome:?}")
                };
                assert_eq!(
                    refusal_name(refu),
                    row[5].as_str(),
                    "row {family} refused for {refu:?}, the tool names {}",
                    row[5]
                );
                refused += 1;
            }
            other => panic!("bad expected verdict {other}"),
        }
        if family == "valid" {
            assert_eq!(
                row[6].as_str(),
                "unsat",
                "valid row {family} not confirmed by cvc5"
            );
            assert_eq!(
                row[7].as_str(),
                "unsat",
                "valid row {family} not confirmed by z3"
            );
        }
        if family != "valid" && row[6].as_str() == "unsat" && row[7].as_str() == "unsat" {
            altered_still_unsat += 1;
        }
    }
    assert_eq!(accepted, 620, "valid rows the kernel accepts");
    assert_eq!(refused, 1010, "altered rows the kernel refuses");
    assert_eq!(
        accepted + refused,
        rows.len(),
        "the kernel checks every row"
    );
    assert_eq!(
        altered_still_unsat, 663,
        "altered rows whose premises are still unsat by both solvers"
    );
}
