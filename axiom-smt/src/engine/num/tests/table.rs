//! The frozen reference table: every real-root row must agree with the
//! kernel — distinct counts, multiplicities in ascending root order, the
//! square-free part, and each isolator row's root identity.

use super::{control, evaluate, generous, is_zero};
use crate::engine::num::univariate::{
    isolate, real_root_count, real_roots_in, square_free_decomposition, square_free_part,
};
use crate::exact::algebraic::UnivariatePolynomial;
use crate::exact::{ExactInteger, ExactRational};

const HEADER: &str = "kind\tpoly_a\tpoly_b\taux\troot_index\tinterval\texpected";

fn uv_ascending(cell: &str) -> UnivariatePolynomial {
    let coeffs: Vec<ExactInteger> = cell
        .split(';')
        .map(|c| ExactInteger::parse(c).expect("fixture coefficients are integers"))
        .collect();
    UnivariatePolynomial::new(coeffs.into_iter().rev().collect())
        .expect("fixture leading coefficient nonzero")
}

/// Primitive, positive leading coefficient: the table's square-free form.
fn square_free_canonical(cell: &str) -> UnivariatePolynomial {
    let p = uv_ascending(cell);
    make_primitive_positive_lc(&p)
}

fn make_primitive_positive_lc(p: &UnivariatePolynomial) -> UnivariatePolynomial {
    let mut coeffs: Vec<ExactInteger> = (0..=p.degree())
        .map(|position| p.coefficient(position).clone())
        .collect();
    let mut divisor = ExactInteger::from(0);
    for c in &coeffs {
        divisor = divisor.gcd(c);
    }
    if divisor.is_negative() {
        divisor = divisor.neg();
    }
    if !divisor.is_zero() {
        coeffs = coeffs
            .iter()
            .map(|c| c.div_exact(&divisor).expect("content divides"))
            .collect();
    }
    if coeffs[p.degree()].is_negative() {
        coeffs = coeffs.iter().map(|c| c.neg()).collect();
    }
    UnivariatePolynomial::new(coeffs.into_iter().rev().collect())
        .expect("canonical form keeps a nonzero leading coefficient")
}

fn split_expected(expected: &str) -> (usize, Vec<u32>, UnivariatePolynomial) {
    let mut parts = expected.splitn(3, '|');
    let n = parts
        .next()
        .and_then(|part| part.strip_prefix("n="))
        .and_then(|value| value.parse::<usize>().ok())
        .expect("row carries n=<count>");
    let mult = parts
        .next()
        .and_then(|part| part.strip_prefix("mult="))
        .expect("row carries mult=")
        .split(',')
        .filter(|cell| !cell.is_empty())
        .map(|cell| cell.parse::<u32>().expect("integer multiplicity"))
        .collect();
    let sqf = parts
        .next()
        .and_then(|part| part.strip_prefix("sqf="))
        .expect("row carries sqf=");
    (n, mult, square_free_canonical(sqf))
}

#[test]
fn reference_table_agrees_on_every_real_root_row() {
    let path = format!(
        "{}/tests/fixtures/num/reference-vectors.tsv",
        env!("CARGO_MANIFEST_DIR")
    );
    let text = std::fs::read_to_string(&path).expect("reference table is frozen in the tree");
    let control = control();
    let budget = generous();
    let mut header_seen = false;
    let mut roots_rows = 0usize;
    let mut interval_rows = 0usize;
    for line in text.lines() {
        if line.starts_with('#') {
            continue;
        }
        if !header_seen {
            assert_eq!(line, HEADER, "column-name row required");
            header_seen = true;
            continue;
        }
        let cells: Vec<&str> = line.split('\t').collect();
        assert_eq!(cells.len(), 7, "row has seven cells");
        match cells[0] {
            "roots" => {
                roots_rows += 1;
                let p = uv_ascending(cells[1]);
                let (n, mult, sqf) = split_expected(cells[6]);
                let count = real_root_count(&control, &budget, &p).expect("count succeeds");
                assert_eq!(count, n, "distinct real-root count: {}", cells[1]);
                assert_eq!(
                    multiplicities_of(&control, &budget, &p),
                    mult,
                    "multiplicities in ascending root order: {}",
                    cells[1]
                );
                let mine = square_free_part(&control, &budget, &p).expect("square-free part");
                assert_eq!(
                    make_primitive_positive_lc(&mine),
                    sqf,
                    "square-free part: {}",
                    cells[1]
                );
            }
            "root_interval" => {
                interval_rows += 1;
                let p = uv_ascending(cells[1]);
                let index: usize = cells[4].parse().expect("root index");
                let claims = isolate(&control, &budget, &p).expect("isolation succeeds");
                let claim = &claims[index];
                let cell = cells[5];
                if let Some(r) = cell.strip_prefix('@') {
                    let r = ExactRational::parse(r).expect("exact root row");
                    assert!(
                        is_zero(&evaluate(&p, &r)),
                        "exact root row: p(r) = 0 for {}",
                        cells[1]
                    );
                    assert!(
                        claim.interval().low() < &r,
                        "exact root row: r inside the interval for {}",
                        cells[1]
                    );
                    assert!(
                        &r < claim.interval().high(),
                        "exact root row: r inside the interval for {}",
                        cells[1]
                    );
                } else {
                    let (lo, hi) = cell.split_once(',').expect("open interval row");
                    let (lo, hi) = (
                        ExactRational::parse(lo).expect("rational endpoint"),
                        ExactRational::parse(hi).expect("rational endpoint"),
                    );
                    assert_eq!(
                        real_roots_in(&control, &budget, &p, &lo, &hi).expect("count succeeds"),
                        1,
                        "row interval isolates one root: {}",
                        cells[1]
                    );
                    let lo = claim.interval().low().clone().max(lo.clone());
                    let hi = claim.interval().high().clone().min(hi.clone());
                    assert!(lo < hi, "intervals overlap: {}", cells[1]);
                    assert_eq!(
                        real_roots_in(&control, &budget, &p, &lo, &hi).expect("count succeeds"),
                        1,
                        "intersection isolates the same root: {}",
                        cells[1]
                    );
                }
            }
            _ => {}
        }
    }
    assert!(header_seen, "column-name row required");
    assert_eq!(roots_rows, 208, "208 roots rows required");
    assert_eq!(interval_rows, 660, "660 root_interval rows required");
}

fn multiplicities_of(
    control: &crate::check_control::CheckControl,
    budget: &crate::engine::num::univariate::NumBudget,
    p: &UnivariatePolynomial,
) -> Vec<u32> {
    let decomposed = square_free_decomposition(control, budget, p).expect("decomposition");
    let claims = isolate(control, budget, p).expect("isolation");
    let mut out = Vec::with_capacity(claims.len());
    for claim in &claims {
        let mut mult = 0u32;
        for (factor, m) in &decomposed {
            let inside = real_roots_in(
                control,
                budget,
                factor,
                claim.interval().low(),
                claim.interval().high(),
            )
            .expect("factor count");
            assert!(
                inside <= 1,
                "the claim interval holds at most one root of the factor"
            );
            mult += m * inside as u32;
        }
        out.push(mult);
    }
    out
}
