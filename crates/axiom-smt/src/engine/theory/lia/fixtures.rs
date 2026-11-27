use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

use super::{ExactRational, Expression, IntegerAtom, Relation};

pub(in super::super) fn q(text: &str) -> ExactRational {
    ExactRational::parse(text).unwrap_or_else(|_| panic!("rational {text:?}"))
}

#[derive(Clone)]
pub(in super::super) struct InputAtom {
    pub(in super::super) relation: Relation,
    pub(in super::super) left: Expression,
    pub(in super::super) right: Expression,
}

#[derive(Clone)]
pub(in super::super) enum Node {
    Atom(u32),
    Not(u32),
    And(u32, u32),
    Or(u32, u32),
    Implies(u32, u32),
    Xor(u32, u32),
}

#[derive(Clone)]
pub(in super::super) struct Row {
    pub(in super::super) id: String,
    pub(in super::super) group: String,
    pub(in super::super) variables: u32,
    pub(in super::super) sorts: Vec<bool>,
    pub(in super::super) atoms: Vec<InputAtom>,
    pub(in super::super) nodes: Vec<Node>,
    pub(in super::super) assertions: Vec<usize>,
    pub(in super::super) status: &'static str,
}

pub(in super::super) const GROUPS: [&str; 9] = [
    "boxes",
    "clauses",
    "difference",
    "gcd",
    "large",
    "mixed",
    "parity",
    "rounding",
    "unbounded",
];

fn relation_of(character: char) -> Relation {
    match character {
        'L' => Relation::LessEqual,
        'l' => Relation::Less,
        'G' => Relation::GreaterEqual,
        'g' => Relation::Greater,
        'E' => Relation::Equal,
        'D' => Relation::Distinct,
        other => panic!("relation {other:?}"),
    }
}

fn expression_of(variables: u32, coefficients: &str, constant: &str) -> Expression {
    let terms: Vec<(u32, ExactRational)> = coefficients
        .split(',')
        .enumerate()
        .map(|(variable, coefficient)| {
            (
                u32::try_from(variable).unwrap(),
                ExactRational::parse(coefficient)
                    .unwrap_or_else(|_| panic!("coefficient {coefficient:?}")),
            )
        })
        .collect();
    assert_eq!(
        terms.len(),
        usize::try_from(variables).unwrap(),
        "atom width"
    );
    Expression {
        terms,
        constant: ExactRational::parse(constant)
            .unwrap_or_else(|_| panic!("constant {constant:?}")),
    }
}

pub(in super::super) fn parse_row(line: &str) -> Row {
    let cells: Vec<&str> = line.split('\t').collect();
    assert_eq!(cells.len(), 9, "row {}", cells[0]);
    let id = cells[0].to_string();
    let group = GROUPS
        .iter()
        .find(|g| **g == cells[1])
        .unwrap_or_else(|| panic!("group {}", cells[1]));
    let variables: u32 = cells[2].parse().unwrap();
    let sorts: Vec<bool> = cells[3]
        .split(',')
        .map(|sort| match sort {
            "Int" => true,
            "Real" => false,
            other => panic!("sort {other:?} in {id}"),
        })
        .collect();
    assert_eq!(sorts.len(), usize::try_from(variables).unwrap(), "row {id}");
    let atoms: Vec<InputAtom> = cells[4]
        .split(';')
        .map(|cell| {
            let parts: Vec<&str> = cell.split(':').collect();
            assert_eq!(parts.len(), 5, "atom {cell:?} in {id}");
            InputAtom {
                relation: relation_of(parts[0].chars().next().unwrap()),
                left: expression_of(variables, parts[1], parts[2]),
                right: expression_of(variables, parts[3], parts[4]),
            }
        })
        .collect();
    let nodes: Vec<Node> = cells[5]
        .split(';')
        .map(|cell| {
            let parts: Vec<&str> = cell.split(',').collect();
            let parse = |text: &str| {
                text.parse()
                    .unwrap_or_else(|_| panic!("node arg {text:?} in {id}"))
            };
            match parts[0] {
                "a" => Node::Atom(parse(parts[1])),
                "n" => Node::Not(parse(parts[1])),
                "&" => Node::And(parse(parts[1]), parse(parts[2])),
                "|" => Node::Or(parse(parts[1]), parse(parts[2])),
                ">" => Node::Implies(parse(parts[1]), parse(parts[2])),
                "^" => Node::Xor(parse(parts[1]), parse(parts[2])),
                other => panic!("node op {other:?} in {id}"),
            }
        })
        .collect();
    let assertions: Vec<usize> = cells[6]
        .split(',')
        .filter(|arg| !arg.is_empty())
        .map(|arg| arg.parse().unwrap())
        .collect();
    let status = match cells[7] {
        "sat" => "sat",
        "unsat" => "unsat",
        other => panic!("status {other:?} in {id}"),
    };
    Row {
        id,
        group: group.to_string(),
        variables,
        sorts,
        atoms,
        nodes,
        assertions,
        status,
    }
}

pub(in super::super) fn fixture_rows() -> Vec<Row> {
    let path = fixture_path();
    let text = std::fs::read_to_string(path).expect("fixture file");
    text.lines()
        .skip(2)
        .filter(|line| !line.is_empty())
        .map(parse_row)
        .collect()
}

fn fixture_path() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/lia/generated-problems.tsv")
}

pub(in super::super) fn original_assertions_hold(row: &Row, model: &[ExactRational]) -> bool {
    let evaluate = |expression: &Expression| {
        let mut sum = expression.constant.clone();
        for (variable, coefficient) in &expression.terms {
            sum = sum.add(&coefficient.mul(&model[usize::try_from(*variable).unwrap()]));
        }
        sum
    };
    let atoms: Vec<bool> = row
        .atoms
        .iter()
        .map(|atom| {
            atom.relation
                .holds(&evaluate(&atom.left), &evaluate(&atom.right))
        })
        .collect();
    let mut values: Vec<bool> = Vec::new();
    for node in &row.nodes {
        values.push(match node {
            Node::Atom(atom) => atoms[usize::try_from(*atom).unwrap()],
            Node::Not(a) => !values[usize::try_from(*a).unwrap()],
            Node::And(a, b) => {
                values[usize::try_from(*a).unwrap()] && values[usize::try_from(*b).unwrap()]
            }
            Node::Or(a, b) => {
                values[usize::try_from(*a).unwrap()] || values[usize::try_from(*b).unwrap()]
            }
            Node::Implies(a, b) => {
                !values[usize::try_from(*a).unwrap()] || values[usize::try_from(*b).unwrap()]
            }
            Node::Xor(a, b) => {
                values[usize::try_from(*a).unwrap()] != values[usize::try_from(*b).unwrap()]
            }
        });
    }
    row.assertions.iter().all(|index| values[*index])
}

/// The per-row evidence the plugin keeps for the branch-and-bound checks:
/// the cost counters, the admitted split clauses with their gap, the
/// records the admissions name, the confirmed-model latch, and the point the latch publishes.
pub(in super::super) struct Evidence {
    pub(in super::super) checks: usize,
    pub(in super::super) pivots: usize,
    pub(in super::super) conflicts: usize,
    pub(in super::super) accepted: usize,
    pub(in super::super) splits: usize,
    pub(in super::super) branches: usize,
    pub(in super::super) disequality: usize,
    pub(in super::super) bound_clauses: usize,
    pub(in super::super) checked_clauses: usize,
    pub(in super::super) budget: usize,
    pub(in super::super) admissions: Vec<(u32, u32, u8)>,
    pub(in super::super) records: BTreeMap<u32, IntegerAtom>,
    pub(in super::super) confirmed: bool,
    pub(in super::super) point: Option<Vec<ExactRational>>,
}
