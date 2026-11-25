//! The fixture file checks: the header counts, and the exact rational
//! evaluation of every sat witness against every assertion, integral
//! variables included.

use std::collections::BTreeSet;
use std::path::{Path, PathBuf};

use crate::exact::{ExactInteger, ExactRational};

use super::GROUPS;

struct Header {
    problems: usize,
    groups: usize,
    seed: u64,
    sat: Vec<(String, usize)>,
    unsat: Vec<(String, usize)>,
}

struct Atom {
    relation: char,
    left: Vec<ExactRational>,
    left_constant: ExactRational,
    right: Vec<ExactRational>,
    right_constant: ExactRational,
}

struct WitnessRow {
    id: String,
    group: String,
    sorts: Vec<bool>,
    atoms: Vec<Atom>,
    nodes: Vec<(char, Vec<usize>)>,
    assertions: Vec<usize>,
    status: &'static str,
    witness: Vec<ExactRational>,
}

fn fixture() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/lia/generated-problems.tsv")
}

fn rational(text: &str) -> ExactRational {
    ExactRational::parse(text).unwrap_or_else(|_| panic!("malformed rational {text:?}"))
}

fn parse_counts(value: &str) -> Vec<(String, usize)> {
    value
        .split(',')
        .filter(|cell| !cell.is_empty())
        .map(|cell| {
            let (group, count) = cell
                .split_once(':')
                .unwrap_or_else(|| panic!("count {cell:?}"));
            (group.to_string(), count.parse().unwrap())
        })
        .collect()
}

fn parse_header(line: &str) -> Header {
    assert!(line.starts_with("# "), "fixture header");
    let mut sat = Vec::new();
    let mut unsat = Vec::new();
    let mut problems = 0usize;
    let mut groups = 0usize;
    let mut seed = 0u64;
    for field in line[2..].split(' ') {
        let (key, value) = field
            .split_once('=')
            .unwrap_or_else(|| panic!("field {field:?}"));
        match key {
            "problems" => problems = value.parse().unwrap(),
            "groups" => groups = value.parse().unwrap(),
            "seed" => seed = value.parse().unwrap(),
            "sat" => sat = parse_counts(value),
            "unsat" => unsat = parse_counts(value),
            "cvc5" | "z3" => assert_eq!(value.len(), 64, "sha256 {key}"),
            other => panic!("unknown header key {other:?}"),
        }
    }
    Header {
        problems,
        groups,
        seed,
        sat,
        unsat,
    }
}

fn load() -> (Header, Vec<WitnessRow>) {
    let text = std::fs::read_to_string(fixture()).expect("fixture file");
    let mut lines = text.lines();
    let header = parse_header(lines.next().expect("header line"));
    assert_eq!(
        lines.next(),
        Some("id\tgroup\tvariables\tsorts\tatoms\tnodes\tassertions\tstatus\twitness"),
        "column line"
    );
    let rows = lines
        .filter(|line| !line.is_empty())
        .map(|line| {
            let cells: Vec<&str> = line.split('\t').collect();
            assert_eq!(cells.len(), 9, "row {}", cells[0]);
            let id = cells[0].to_string();
            let group = GROUPS
                .iter()
                .find(|g| **g == cells[1])
                .map(|g| g.to_string())
                .unwrap_or_else(|| panic!("group {}", cells[1]));
            let variables: usize = cells[2].parse().unwrap();
            let sorts: Vec<bool> = cells[3]
                .split(',')
                .map(|sort| match sort {
                    "Int" => true,
                    "Real" => false,
                    other => panic!("sort {other:?}"),
                })
                .collect();
            assert_eq!(sorts.len(), variables, "row {id}");
            let atoms = cells[4]
                .split(';')
                .map(|cell| {
                    let parts: Vec<&str> = cell.split(':').collect();
                    assert_eq!(parts.len(), 5, "atom {cell:?} in {id}");
                    Atom {
                        relation: parts[0].chars().next().unwrap(),
                        left: parts[1].split(',').map(rational).collect(),
                        left_constant: rational(parts[2]),
                        right: parts[3].split(',').map(rational).collect(),
                        right_constant: rational(parts[4]),
                    }
                })
                .collect();
            let nodes = cells[5]
                .split(';')
                .map(|cell| {
                    let parts: Vec<&str> = cell.split(',').collect();
                    let op = parts[0].chars().next().unwrap();
                    let args = parts[1..]
                        .iter()
                        .map(|arg| {
                            arg.parse()
                                .unwrap_or_else(|_| panic!("node arg {arg:?} in {id}"))
                        })
                        .collect();
                    (op, args)
                })
                .collect();
            let assertions = cells[6]
                .split(',')
                .filter(|arg| !arg.is_empty())
                .map(|arg| arg.parse().unwrap())
                .collect();
            let status = match cells[7] {
                "sat" => "sat",
                "unsat" => "unsat",
                other => panic!("status {other:?} in {id}"),
            };
            let witness = cells[8]
                .split(',')
                .filter(|arg| !arg.is_empty())
                .map(rational)
                .collect();
            WitnessRow {
                id,
                group,
                sorts,
                atoms,
                nodes,
                assertions,
                status,
                witness,
            }
        })
        .collect();
    (header, rows)
}

fn atom_holds(atom: &Atom, witness: &[ExactRational]) -> bool {
    let side = |terms: &[ExactRational], constant: &ExactRational| -> ExactRational {
        let mut value = constant.clone();
        for (coefficient, variable) in terms.iter().zip(witness) {
            value = value.add(&coefficient.mul(variable));
        }
        value
    };
    let left = side(&atom.left, &atom.left_constant);
    let right = side(&atom.right, &atom.right_constant);
    match atom.relation {
        'L' => left <= right,
        'l' => left < right,
        'G' => left >= right,
        'g' => left > right,
        'E' => left == right,
        'D' => left != right,
        other => panic!("relation {other:?}"),
    }
}

fn node_values(row: &WitnessRow) -> Vec<bool> {
    let mut values: Vec<bool> = Vec::new();
    for (op, args) in &row.nodes {
        let value = match op {
            'a' => atom_holds(&row.atoms[args[0]], &row.witness),
            'n' => !values[args[0]],
            '&' | '|' | '>' | '^' => {
                let (a, b) = (values[args[0]], values[args[1]]);
                match op {
                    '&' => a && b,
                    '|' => a || b,
                    '>' => !a || b,
                    _ => a != b,
                }
            }
            other => panic!("node op {other:?}"),
        };
        values.push(value);
    }
    values
}

#[test]
fn fixture_counts_match_the_header() {
    let (header, rows) = load();
    assert_eq!(rows.len(), 3600, "row count");
    assert_eq!(header.problems, rows.len(), "header problem count");
    assert_eq!(header.groups, GROUPS.len(), "header group count");
    assert_eq!(header.seed, 20261013, "header seed");
    assert_eq!(
        rows.iter()
            .map(|row| row.id.as_str())
            .collect::<BTreeSet<_>>()
            .len(),
        rows.len(),
        "identities are unique"
    );
    for group in GROUPS {
        assert_eq!(
            rows.iter().filter(|row| row.group == group).count(),
            400,
            "group {group}"
        );
    }
    let header_count = |counts: &[(String, usize)], group: &str| -> usize {
        counts
            .iter()
            .find(|(name, _)| name == group)
            .map(|&(_, count)| count)
            .unwrap_or(0)
    };
    for row_status in ["sat", "unsat"] {
        let counts = if row_status == "sat" {
            &header.sat
        } else {
            &header.unsat
        };
        for group in GROUPS {
            let actual = rows
                .iter()
                .filter(|row| row.group == group && row.status == row_status)
                .count();
            assert_eq!(actual, header_count(counts, group), "{group} {row_status}");
        }
    }
    let sat_total = header.sat.iter().map(|&(_, count)| count).sum::<usize>();
    let unsat_total = header.unsat.iter().map(|&(_, count)| count).sum::<usize>();
    assert_eq!(
        sat_total + unsat_total,
        header.problems,
        "header status totals"
    );
    assert_eq!(
        rows.iter().filter(|row| row.status == "sat").count(),
        sat_total,
        "sat total"
    );
    assert!(header.sat.iter().all(|&(_, count)| count > 0));
    assert!(header.unsat.iter().all(|&(_, count)| count > 0));
}

#[test]
fn every_sat_witness_holds_every_assertion_exactly() {
    let (_header, rows) = load();
    for row in &rows {
        if row.status == "unsat" {
            assert!(
                row.witness.is_empty(),
                "unsat row {} carries no witness",
                row.id
            );
            continue;
        }
        assert_eq!(row.witness.len(), row.sorts.len(), "row {}", row.id);
        for (is_int, value) in row.sorts.iter().zip(&row.witness) {
            if *is_int {
                assert_eq!(
                    value.denominator(),
                    ExactInteger::from(1),
                    "row {} witness {value}",
                    row.id
                );
            }
        }
        let values = node_values(row);
        for assertion in &row.assertions {
            assert!(
                values[*assertion],
                "row {} assertion {assertion} fails at its witness",
                row.id
            );
        }
    }
}
