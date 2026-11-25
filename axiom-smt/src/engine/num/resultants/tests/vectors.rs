//! The frozen resultant reference table: every row must agree with the kernel
//! as a normal form — the resultant, the discriminant, and the zero and
//! constant conventions. A malformed row, an unknown kind, or a row count
//! below the header's count fails the test.

use super::{budget, ctrl, rpoly, vv, zero, Vv};
use crate::engine::num::resultants::{discriminant, resultant};
use crate::exact::polynomial::Polynomial;
use crate::exact::ExactRational;

const HEADER: &str = "kind\tpoly_a\tpoly_b\tvar\texpected";
const KINDS: &[&str] = &[
    "res",
    "res_common",
    "res_lcpoly",
    "res_wide",
    "res_swap",
    "res_const_f",
    "res_const_g",
    "res_zero_f_const",
    "res_zero_g_const",
    "res_zero_zero",
    "res_zero_f",
    "res_zero_g",
    "disc",
    "disc_lin",
];

/// A canonical rational cell: integer or n/d, denominator positive.
fn rat_cell(cell: &str) -> ExactRational {
    ExactRational::parse(cell).expect("canonical rational cell")
}

/// An MVP cell: terms `"[e0,e1,e2]coef"` joined by `|`, zero as `0`.
fn mvp_cell(cell: &str) -> Polynomial<Vv> {
    if cell == "0" {
        return zero();
    }
    let terms: Vec<(ExactRational, Vec<(Vv, u32)>)> = cell
        .split('|')
        .map(|term| {
            let (exps, coef) = term.split_once(']').expect("MVP term has an exponent list");
            let exps = exps
                .strip_prefix('[')
                .expect("MVP term opens with a bracket")
                .split(',')
                .map(|e| e.parse().expect("MVP exponent"))
                .collect::<Vec<u32>>();
            assert_eq!(exps.len(), 3, "MVP term has three exponents: {term}");
            let mon = exps
                .iter()
                .enumerate()
                .filter(|&(_, e)| *e > 0)
                .map(|(v, e)| (vv(v as u32), *e))
                .collect();
            (rat_cell(coef), mon)
        })
        .collect();
    rpoly(&terms)
}

#[test]
fn resultant_table_agrees_on_every_row() {
    let path = format!(
        "{}/tests/fixtures/num/resultant-vectors.tsv",
        env!("CARGO_MANIFEST_DIR")
    );
    let text = std::fs::read_to_string(&path).expect("resultant table is frozen in the tree");
    let control = ctrl();
    let budget = budget();
    let mut header_seen = false;
    let mut declared = 0usize;
    let mut seen = 0usize;
    let mut per_kind: Vec<(&str, bool)> = KINDS.iter().map(|k| (*k, false)).collect();
    for line in text.lines() {
        if line.starts_with('#') {
            if let Some(n) = line.strip_prefix("# rows ") {
                declared = n.parse().expect("row count in the header");
            }
            continue;
        }
        if !header_seen {
            assert_eq!(line, HEADER, "column-name row required");
            header_seen = true;
            continue;
        }
        let cells: Vec<&str> = line.split('\t').collect();
        assert_eq!(cells.len(), 5, "row has five cells: {line}");
        assert!(KINDS.contains(&cells[0]), "unknown kind: {}", cells[0]);
        per_kind
            .iter_mut()
            .find(|(k, _)| *k == cells[0])
            .expect("kind accounted")
            .1 = true;
        let var = vv(cells[3].parse().expect("eliminated variable index"));
        let expected = mvp_cell(cells[4]);
        seen += 1;
        match cells[0] {
            "disc" | "disc_lin" => {
                let f = mvp_cell(cells[1]);
                let got = discriminant(&f, var, &budget, &control).expect("discriminant succeeds");
                assert_eq!(got, expected, "discriminant: {line}");
            }
            _ => {
                let f = mvp_cell(cells[1]);
                let g = mvp_cell(cells[2]);
                let got = resultant(&f, &g, var, &budget, &control).expect("resultant succeeds");
                assert_eq!(got, expected, "resultant: {line}");
            }
        }
    }
    assert!(header_seen, "column-name row required");
    assert!(declared > 0, "row count declared in the header");
    assert!(
        seen >= declared,
        "the table holds {seen} rows, the header declares {declared}"
    );
    for (kind, present) in per_kind {
        assert!(present, "kind {kind} is missing from the table");
    }
}
