//! The frozen reference table's sign and comparison rows are this unit's
//! oracle. Each sign row's claim — defining polynomial, interval, index —
//! validates, and the kernel's sign of the evaluated polynomial at that root
//! agrees with the expected value. Each comparison row's two claims validate
//! and the kernel's order agrees. A disagreement fails the test and names the
//! row; the table is never repaired from a mismatch.

use super::{control, generous};
use crate::engine::num::univariate::isolate;
use crate::engine::num::value::{compare, sign_at, validate, AlgebraicValue};
use crate::exact::algebraic::{
    AlgebraicNumberClaim, RationalInterval, RootSelector, UnivariatePolynomial,
};
use crate::exact::{ExactInteger, ExactRational};

const HEADER: &str = "kind\tpoly_a\tpoly_b\taux\troot_index\tinterval\texpected";

fn lcm_int(a: &ExactInteger, b: &ExactInteger) -> ExactInteger {
    let g = a.abs().gcd(&b.abs());
    a.mul(b)
        .abs()
        .div_exact(&g)
        .expect("the gcd divides the product")
}

/// Parse a fixture polynomial cell into an integer polynomial: rational
/// coefficients are scaled by the least common multiple of their denominators,
/// which is a positive factor and leaves every root and sign unchanged.
fn uv_cell(cell: &str) -> UnivariatePolynomial {
    let terms: Vec<ExactRational> = cell
        .split(';')
        .map(|c| ExactRational::parse(c).expect("fixture coefficient is rational"))
        .collect();
    let mut lcm = ExactInteger::from(1);
    for t in &terms {
        lcm = lcm_int(&lcm, &t.denominator());
    }
    let lr = ExactRational::from_integer(lcm);
    let coeffs: Vec<ExactInteger> = terms.iter().map(|t| t.mul(&lr).numerator()).collect();
    UnivariatePolynomial::new(coeffs.into_iter().rev().collect())
        .expect("fixture leading coefficient nonzero")
}

/// Validate the claim a sign row names: the defining polynomial, its interval
/// cell, and its root index.
fn value_from_interval(p: &UnivariatePolynomial, index: usize, interval: &str) -> AlgebraicValue {
    let (lo, hi) = interval.split_once(',').expect("open interval cell");
    let selector = RootSelector::new(p.clone(), index).expect("index in range");
    let interval = RationalInterval::new(
        ExactRational::parse(lo).expect("rational endpoint"),
        ExactRational::parse(hi).expect("rational endpoint"),
    )
    .expect("open interval");
    validate(
        &control(),
        &generous(),
        &AlgebraicNumberClaim::new(selector, interval),
    )
    .expect("sign row claim validates")
}

/// Validate the isolate claim for root `index` of `p` (comparison rows carry
/// no interval; the kernel supplies the isolator).
fn value_from_isolation(p: &UnivariatePolynomial, index: usize) -> AlgebraicValue {
    let claims = isolate(&control(), &generous(), p).expect("isolation succeeds");
    assert!(
        index < claims.len(),
        "row root index is a real root of the polynomial"
    );
    validate(&control(), &generous(), &claims[index]).expect("isolator claim validates")
}

#[test]
fn reference_table_sign_and_comparison_rows_agree() {
    let path = format!(
        "{}/tests/fixtures/num/reference-vectors.tsv",
        env!("CARGO_MANIFEST_DIR")
    );
    let text = std::fs::read_to_string(&path).expect("reference table is frozen in the tree");
    let control = control();
    let budget = generous();
    let mut header_seen = false;
    let mut sign_rows = 0usize;
    let mut compare_rows = 0usize;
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
            "sign" => {
                sign_rows += 1;
                let defining = uv_cell(cells[1]);
                let index: usize = cells[4].parse().expect("root index");
                let value = value_from_interval(&defining, index, cells[5]);
                let evaluated = uv_cell(cells[2]);
                let got = sign_at(&control, &budget, &value, &evaluated).expect("sign succeeds");
                let want = match cells[6] {
                    "0" => 0,
                    "+1" => 1,
                    "-1" => -1,
                    other => panic!("unexpected sign expected cell {other:?}"),
                };
                assert_eq!(
                    got, want,
                    "sign row: sign of {} at root {} (interval {}) of {} is {} not {}",
                    cells[2], index, cells[5], cells[1], got, want
                );
            }
            "compare" => {
                compare_rows += 1;
                let left = uv_cell(cells[1]);
                let right = uv_cell(cells[2]);
                let left_index: usize = cells[4].parse().expect("left root index");
                let right_index: usize = cells[3].parse().expect("right root index");
                let a = value_from_isolation(&left, left_index);
                let b = value_from_isolation(&right, right_index);
                let got = compare(&control, &budget, &a, &b).expect("comparison succeeds");
                let want = match cells[6] {
                    "less" => std::cmp::Ordering::Less,
                    "equal" => std::cmp::Ordering::Equal,
                    "greater" => std::cmp::Ordering::Greater,
                    other => panic!("unexpected compare expected cell {other:?}"),
                };
                assert_eq!(
                    got, want,
                    "compare row: root {} of {} vs root {} of {} is {:?} not {:?}:",
                    left_index, cells[1], right_index, cells[2], got, want
                );
            }
            _ => {}
        }
    }
    assert!(header_seen, "column-name row required");
    assert_eq!(sign_rows, 2140, "2140 sign rows required");
    assert_eq!(compare_rows, 150, "150 comparison rows required");
}
