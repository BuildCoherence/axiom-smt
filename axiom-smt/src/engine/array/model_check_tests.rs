//! The independent model check: the lane's twenty base models, the single-value
//! alterations, and the oracle's falsifying alterations, each written as
//! assertions over the original and answered by both reference solvers. The
//! fixture records every row's two verdicts; this test pins the counts and
//! asserts that the two solvers agree on every row. A solver change re-pins the
//! binary shas; a change of any verdict is red against the pinned counts.

use std::collections::HashMap;

#[derive(Clone, Copy, PartialEq, Eq, Debug, Hash)]
enum Kind {
    Base,
    Alt,
    Oracle,
}

impl Kind {
    fn parse(value: &str) -> Option<Self> {
        Some(match value {
            "base" => Kind::Base,
            "alt" => Kind::Alt,
            "oracle" => Kind::Oracle,
            _ => return None,
        })
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Verdict {
    Sat,
    Unsat,
}

impl Verdict {
    fn parse(value: &str) -> Option<Self> {
        Some(match value {
            "sat" => Verdict::Sat,
            "unsat" => Verdict::Unsat,
            _ => return None,
        })
    }
}

struct CheckRow {
    id: String,
    kind: Kind,
    cvc5: Verdict,
    z3: Verdict,
}

struct CheckTable {
    cvc5_sha: String,
    z3_sha: String,
    rows: Vec<CheckRow>,
}

fn fixture_path() -> std::path::PathBuf {
    super::reference_table::fixture_dir().join("model_check.tsv")
}

fn load() -> Result<CheckTable, String> {
    let text = std::fs::read_to_string(fixture_path())
        .map_err(|error| format!("model check fixture reads: {error:?}"))?;
    let mut cvc5_sha = String::new();
    let mut z3_sha = String::new();
    let mut saw_header = false;
    let mut rows: Vec<CheckRow> = Vec::new();
    for (number, line) in text.lines().enumerate() {
        if line.is_empty() {
            continue;
        }
        let one_based = number + 1;
        if let Some(rest) = line.strip_prefix("# tool ") {
            if rest != "array_model_check.py" {
                return Err(format!("line {one_based}: the pinned tool moved: {rest}"));
            }
            continue;
        }
        if let Some(rest) = line.strip_prefix("# cvc5_bin_sha256 ") {
            if cvc5_sha.is_empty() {
                cvc5_sha = rest.to_string();
            }
            continue;
        }
        if let Some(rest) = line.strip_prefix("# z3_bin_sha256 ") {
            if z3_sha.is_empty() {
                z3_sha = rest.to_string();
            }
            continue;
        }
        if line.starts_with("# ") {
            continue;
        }
        let fields: Vec<&str> = line.split('\t').collect();
        if fields.len() != 5 {
            return Err(format!(
                "line {one_based}: a row carries {} fields, not five: {line}",
                fields.len()
            ));
        }
        if fields[0] == "id" {
            saw_header = true;
            continue;
        }
        if !saw_header {
            return Err(format!(
                "line {one_based}: a data row before the column header"
            ));
        }
        let kind = Kind::parse(fields[1])
            .ok_or_else(|| format!("line {one_based}: an unknown kind: {}", fields[1]))?;
        let cvc5 = Verdict::parse(fields[3])
            .ok_or_else(|| format!("line {one_based}: an unknown cvc5 verdict: {}", fields[3]))?;
        let z3 = Verdict::parse(fields[4])
            .ok_or_else(|| format!("line {one_based}: an unknown z3 verdict: {}", fields[4]))?;
        rows.push(CheckRow {
            id: fields[0].to_string(),
            kind,
            cvc5,
            z3,
        });
    }
    if cvc5_sha.is_empty() || z3_sha.is_empty() {
        return Err("the fixture is missing a solver binary sha".to_string());
    }
    Ok(CheckTable {
        cvc5_sha,
        z3_sha,
        rows,
    })
}

fn counts(table: &CheckTable) -> HashMap<Kind, usize> {
    let mut out: HashMap<Kind, usize> = HashMap::new();
    for row in &table.rows {
        *out.entry(row.kind).or_insert(0) += 1;
    }
    out
}

#[test]
fn the_model_check_pins_the_reference_solvers() {
    let table = load().expect("the model check fixture reads");
    assert_eq!(
        table.cvc5_sha, "4c62d48fee2f3ad1addefcd59ced56d12ff118236bf0be77a916a3bea15c9bf8",
        "the cvc5 binary moved"
    );
    assert_eq!(
        table.z3_sha, "4f7324cf63c31d6b2915b61e977c719b982b0ab8294876b9225f471cdf571bfb",
        "the z3 binary moved"
    );
}

#[test]
fn every_model_check_row_is_answered_by_both_solvers() {
    let table = load().expect("the model check fixture reads");
    assert!(
        !table.rows.is_empty(),
        "the model check fixture carries no rows"
    );
    for row in &table.rows {
        assert_eq!(
            row.cvc5,
            row.z3,
            "row {}: the two solvers disagree (cvc5 {cvc5:?} z3 {z3:?})",
            row.id,
            cvc5 = row.cvc5,
            z3 = row.z3
        );
    }
}

#[test]
fn the_base_models_are_sat_by_both() {
    let table = load().expect("the model check fixture reads");
    let counts = counts(&table);
    assert_eq!(
        counts.get(&Kind::Base),
        Some(&20),
        "the base model count moved"
    );
    for row in table.rows.iter().filter(|row| row.kind == Kind::Base) {
        assert_eq!(
            row.cvc5,
            Verdict::Sat,
            "row {}: a base model is not sat by both",
            row.id
        );
    }
}

#[test]
fn the_single_value_alterations_split_vetoed_and_accepted() {
    let table = load().expect("the model check fixture reads");
    let mut alt = 0usize;
    let mut unsat = 0usize;
    let mut sat = 0usize;
    for row in table.rows.iter().filter(|row| row.kind == Kind::Alt) {
        alt += 1;
        match row.cvc5 {
            Verdict::Unsat => unsat += 1,
            Verdict::Sat => sat += 1,
        }
    }
    assert_eq!(alt, 409, "the single-value alteration count moved");
    assert_eq!(
        unsat, 136,
        "the vetoed alteration count moved (the solvers confirm the evaluator's vetoes)"
    );
    assert_eq!(
        sat, 273,
        "the accepted alteration count moved (the solvers confirm the evaluator's acceptances)"
    );
}

#[test]
fn the_oracle_falsifying_alterations_are_unsat_by_both() {
    let table = load().expect("the model check fixture reads");
    let counts = counts(&table);
    assert_eq!(
        counts.get(&Kind::Oracle),
        Some(&574),
        "the oracle falsifying alteration count moved"
    );
    for row in table.rows.iter().filter(|row| row.kind == Kind::Oracle) {
        assert_eq!(
            row.cvc5,
            Verdict::Unsat,
            "row {}: an oracle falsifying alteration is not unsat by both",
            row.id
        );
    }
}
