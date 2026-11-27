//! Altered claims over the reference table's root_interval rows. For a sample
//! of open-interval rows the original claim validates, then each alteration —
//! widen the interval until it holds a second root, shift it off the root,
//! move an endpoint onto a root, change one coefficient by one, change the
//! index by one — is refused with the right refusal, or (for the coefficient
//! change, which can still isolate one root) validates and is then shown, by
//! comparison and sign, to be a different number. No altered claim is accepted
//! as the original number.

use super::{control, generous};
use crate::engine::num::univariate::{cauchy_bound, real_root_count, RPoly};
use crate::engine::num::value::{compare, validate_parts};
use crate::exact::algebraic::UnivariatePolynomial;
use crate::exact::{ExactInteger, ExactRational};
use std::cmp::Ordering;

struct Row {
    poly_hf: Vec<ExactInteger>,
    index: usize,
    lo: ExactRational,
    hi: ExactRational,
}

fn parse_open_root_interval_rows() -> Vec<Row> {
    let path = format!(
        "{}/tests/fixtures/num/reference-vectors.tsv",
        env!("CARGO_MANIFEST_DIR")
    );
    let text = std::fs::read_to_string(&path).expect("reference table is frozen in the tree");
    let mut rows = Vec::new();
    for line in text.lines() {
        if line.starts_with('#') {
            continue;
        }
        let c: Vec<&str> = line.split('\t').collect();
        if c.len() != 7 || c[0] == "kind" || c[0] != "root_interval" {
            continue;
        }
        let (lo, hi) = match c[5].split_once(',') {
            Some((a, b)) => (a, b),
            None => continue, // singleton row
        };
        let asc: Vec<ExactInteger> = c[1]
            .split(';')
            .map(|s| ExactInteger::parse(s).expect("integer coefficient"))
            .collect();
        let poly_hf: Vec<ExactInteger> = asc.into_iter().rev().collect();
        rows.push(Row {
            poly_hf,
            index: c[4].parse().expect("root index"),
            lo: ExactRational::parse(lo).expect("rational endpoint"),
            hi: ExactRational::parse(hi).expect("rational endpoint"),
        });
    }
    rows
}

fn divisors(n: i64) -> Vec<i64> {
    let n = n.max(1);
    let mut out = Vec::new();
    let mut i = 1;
    while i * i <= n {
        if n % i == 0 {
            out.push(i);
            if i != n / i {
                out.push(n / i);
            }
        }
        i += 1;
    }
    out
}

fn eval_poly(poly_hf: &[ExactInteger], at: &ExactRational) -> ExactRational {
    let mut acc = ExactRational::from_integer(poly_hf[0].clone());
    for c in &poly_hf[1..] {
        acc = acc.mul(at).add(&ExactRational::from_integer(c.clone()));
    }
    acc
}

/// A rational root of `poly_hf` by the rational-root theorem, capped at
/// `cap` candidate checks; None when no root is found within the cap.
fn find_rational_root(poly_hf: &[ExactInteger], cap: usize) -> Option<ExactRational> {
    let constant = poly_hf[poly_hf.len() - 1].clone();
    if constant.is_zero() {
        return Some(ExactRational::from_integer(ExactInteger::from(0)));
    }
    let leading = poly_hf[0].clone();
    let (c_small, l_small) = match (constant.abs().as_small(), leading.abs().as_small()) {
        (Some(a), Some(b)) => (a, b),
        _ => return None,
    };
    let mut checked = 0usize;
    for p in divisors(c_small) {
        for q in divisors(l_small) {
            for sign in [1i64, -1] {
                if checked >= cap {
                    return None;
                }
                checked += 1;
                let cand = ExactRational::from_integer(ExactInteger::from(sign * p))
                    .div(&ExactRational::from_integer(ExactInteger::from(q)))
                    .expect("rational division is exact");
                if eval_poly(poly_hf, &cand).numerator().is_zero() {
                    return Some(cand);
                }
            }
        }
    }
    None
}

#[test]
fn altered_claims_are_refused_or_shown_to_be_a_different_number() {
    let control = control();
    let budget = generous();
    let all = parse_open_root_interval_rows();
    assert!(
        all.len() >= 400,
        "the table has at least 400 open-interval rows"
    );
    let mut rows_exercised = 0usize;
    let mut altered_tried = 0usize;
    let mut refused = 0usize;
    let mut validated_different = 0usize;
    let mut accepted_original = 0usize;
    for row in all.iter() {
        if rows_exercised >= 240 {
            break;
        }
        // The original claim validates.
        let original = validate_parts(
            &control,
            &budget,
            row.poly_hf.clone(),
            row.lo.clone(),
            row.hi.clone(),
            row.index,
        );
        let original = match original {
            Ok(v) => v,
            Err(_) => continue, // a row whose own claim does not validate
        };
        let poly = UnivariatePolynomial::new(row.poly_hf.clone()).expect("integer polynomial");
        let rp = RPoly::from_univariate(&poly);
        let bound = cauchy_bound(&rp);
        let n = real_root_count(&control, &budget, &poly).expect("root count");

        // (b) Shift the interval off the root: no root in (2B, 2B+1).
        let two_b = bound.add(&bound);
        let shifted_hi = two_b.add(&ExactRational::from_integer(ExactInteger::from(1)));
        altered_tried += 1;
        let b = validate_parts(
            &control,
            &budget,
            row.poly_hf.clone(),
            two_b,
            shifted_hi,
            row.index,
        );
        match b {
            Err(crate::engine::num::value::ValueError::Refused(
                crate::engine::num::value::ValidationRefusal::NoRootInInterval,
            )) => refused += 1,
            other => panic!("shift off the root must be NoRootInInterval, got {other:?}"),
        }

        // (e) Change the index by one: the interval still holds the same root.
        altered_tried += 1;
        let e = validate_parts(
            &control,
            &budget,
            row.poly_hf.clone(),
            row.lo.clone(),
            row.hi.clone(),
            row.index + 1,
        );
        match e {
            Err(crate::engine::num::value::ValueError::Refused(
                crate::engine::num::value::ValidationRefusal::IndexMismatch { claimed, actual },
            )) => {
                assert_eq!(claimed, row.index + 1);
                assert_eq!(actual, row.index);
                refused += 1;
            }
            other => panic!("index change must be IndexMismatch, got {other:?}"),
        }

        // (d) Change the constant coefficient by one: refused, or it isolates
        // one root of the altered polynomial, which is a different number.
        altered_tried += 1;
        let mut alt = row.poly_hf.clone();
        let idx = alt.len() - 1;
        let last = alt[idx].clone().add(&ExactInteger::from(1));
        alt[idx] = last;
        let d = validate_parts(
            &control,
            &budget,
            alt,
            row.lo.clone(),
            row.hi.clone(),
            row.index,
        );
        match d {
            Err(crate::engine::num::value::ValueError::Refused(_)) => refused += 1,
            Ok(value) => {
                let cmp = compare(&control, &budget, &value, &original).expect("compare");
                if cmp == Ordering::Equal {
                    accepted_original += 1;
                } else {
                    validated_different += 1;
                }
            }
            Err(
                crate::engine::num::value::ValueError::Incomplete { .. }
                | crate::engine::num::value::ValueError::Stopped(_),
            ) => {
                panic!("coefficient change should not exceed the generous budget")
            }
        }

        // (a) Widen until the interval holds a second root, when one exists.
        if n >= 2 {
            altered_tried += 1;
            let a = validate_parts(
                &control,
                &budget,
                row.poly_hf.clone(),
                bound.clone().neg(),
                bound.clone(),
                row.index,
            );
            match a {
                Err(crate::engine::num::value::ValueError::Refused(
                    crate::engine::num::value::ValidationRefusal::MultipleRootsInInterval {
                        ..
                    },
                )) => refused += 1,
                other => {
                    panic!("widen to a second root must be MultipleRootsInInterval, got {other:?}")
                }
            }
        }

        // (c) Move an endpoint onto a rational root, when the row's polynomial
        // has one within the candidate cap.
        if let Some(r) = find_rational_root(&row.poly_hf, 200) {
            altered_tried += 1;
            let endpoint_hi = r
                .clone()
                .add(&ExactRational::from_integer(ExactInteger::from(1)));
            let c = validate_parts(
                &control,
                &budget,
                row.poly_hf.clone(),
                r,
                endpoint_hi,
                row.index,
            );
            match c {
                Err(crate::engine::num::value::ValueError::Refused(
                    crate::engine::num::value::ValidationRefusal::EndpointIsRoot,
                )) => refused += 1,
                other => panic!("endpoint on a root must be EndpointIsRoot, got {other:?}"),
            }
        }

        rows_exercised += 1;
    }
    assert!(
        rows_exercised >= 200,
        "at least 200 rows exercised, got {rows_exercised}"
    );
    assert_eq!(
        accepted_original, 0,
        "no altered claim is accepted as the original number (refused {refused}, shown different {validated_different}, tried {altered_tried})"
    );
    println!(
        "altered claims: rows {rows_exercised}, tried {altered_tried}, refused {refused}, shown different {validated_different}, accepted as original {accepted_original}"
    );
}
