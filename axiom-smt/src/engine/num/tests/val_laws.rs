//! The laws of the validated value on a mixed corpus: rational and irrational
//! roots, and the same number named by several different polynomials and
//! intervals. Comparison is a total preorder — reflexive, antisymmetric,
//! transitive — and equal values give the same sign of every tested
//! polynomial. A rational root is a value like any other: it compares equal
//! to the same number named by another polynomial, and its sign is exact.

use super::{control, generous, uv_ints, value_of};
use crate::engine::num::value::{compare, sign_at, AlgebraicValue};
use crate::exact::algebraic::UnivariatePolynomial;
use std::cmp::Ordering;

/// (defining polynomial ascending, root index, interval low, interval high)
type Spec = (&'static [i64], usize, i64, i64);

/// A corpus grouped by the real number each group names; a group is one
/// number under several defining polynomials and intervals.
fn corpus() -> Vec<Vec<Spec>> {
    vec![
        // sqrt(2)
        vec![
            (&[-2, 0, 1], 1, 1, 2),       // x^2 - 2
            (&[-4, 0, 0, 0, 1], 1, 1, 2), // x^4 - 4
            (&[-4, 0, 2], 1, 1, 2),       // 2x^2 - 4
            (&[-2, 0, 1], 1, 0, 3),       // x^2 - 2, wider
        ],
        // -sqrt(2)
        vec![(&[-2, 0, 1], 0, -2, -1), (&[-4, 0, 0, 0, 1], 0, -2, -1)],
        // sqrt(3)
        vec![(&[-3, 0, 1], 1, 1, 2), (&[-3, 0, 1], 1, 0, 4)],
        // -sqrt(3)
        vec![(&[-3, 0, 1], 0, -2, -1)],
        // cube root of 2
        vec![(&[-2, 0, 0, 1], 0, 0, 2), (&[-2, 0, 0, 1], 0, -1, 3)],
        // 1/2
        vec![
            (&[-1, 2], 0, 0, 1),    // 2x - 1
            (&[-2, 4], 0, 0, 1),    // 4x - 2
            (&[-3, 5, 2], 1, 0, 1), // (2x - 1)(x + 3)
        ],
        // 3
        vec![
            (&[-3, 1], 0, 2, 4),
            (&[-9, 0, 1], 1, 2, 4),
            (&[-9, 0, 1], 1, 0, 5),
        ],
        // -2
        vec![
            (&[4, 2], 0, -3, -1),
            (&[-4, 0, 1], 0, -3, -1),
            (&[8, 0, 0, 1], 0, -3, -1),
        ],
        // 2
        vec![
            (&[-4, 2], 0, 1, 3),
            (&[-4, 0, 1], 1, 1, 3),
            (&[-4, 0, 1], 1, 0, 5),
        ],
        // 1
        vec![(&[-1, 1], 0, 0, 2), (&[-1, 0, 1], 1, 0, 2)],
        // 0
        vec![(&[0, 1], 0, -1, 1), (&[0, 0, 0, 1], 0, -1, 1)],
        // sqrt(5)
        vec![(&[-5, 0, 1], 1, 2, 3)],
        // -sqrt(5)
        vec![(&[-5, 0, 1], 0, -3, -2)],
        // 7/2
        vec![(&[-7, 2], 0, 3, 4)],
    ]
}

fn make(specs: &[Spec]) -> Vec<AlgebraicValue> {
    let mut out = Vec::with_capacity(specs.len());
    for (coeffs, index, lo, hi) in specs {
        let poly = uv_ints(coeffs);
        out.push(value_of(&poly, *index, &lo.to_string(), &hi.to_string()));
    }
    out
}

fn rev(o: Ordering) -> Ordering {
    match o {
        Ordering::Less => Ordering::Greater,
        Ordering::Equal => Ordering::Equal,
        Ordering::Greater => Ordering::Less,
    }
}

fn leq(o: Ordering) -> bool {
    o != Ordering::Greater
}

fn geq(o: Ordering) -> bool {
    o != Ordering::Less
}

fn comparison_matrix(values: &[AlgebraicValue]) -> Vec<Vec<Ordering>> {
    let control = control();
    let budget = generous();
    let n = values.len();
    let mut o = vec![vec![Ordering::Equal; n]; n];
    for (ai, row) in o.iter_mut().enumerate() {
        for (bi, cell) in row.iter_mut().enumerate() {
            *cell =
                compare(&control, &budget, &values[ai], &values[bi]).expect("comparison succeeds");
        }
    }
    o
}

#[allow(clippy::needless_range_loop)] // invariants are checked over matrix indices, including transposes
#[test]
fn comparison_is_a_total_preorder_and_equal_values_agree_on_signs() {
    let groups = corpus();
    let mut values = Vec::new();
    for group in &groups {
        values.extend(make(group));
    }
    assert!(values.len() >= 30, "corpus is at least 30 values");

    // Identity: the same number named by different polynomials and intervals
    // compares equal within each group.
    let control = control();
    let budget = generous();
    for group in &groups {
        let g = make(group);
        for a in 0..g.len() {
            for b in a..g.len() {
                assert_eq!(
                    compare(&control, &budget, &g[a], &g[b]).expect("compare"),
                    Ordering::Equal,
                    "the same number under different polynomials compares equal"
                );
            }
        }
    }

    let o = comparison_matrix(&values);
    let n = values.len();
    for a in 0..n {
        for b in 0..n {
            assert_eq!(o[a][b], rev(o[b][a]), "antisymmetry");
            if a == b {
                assert_eq!(o[a][b], Ordering::Equal, "reflexive");
            }
        }
    }
    for a in 0..n {
        for b in 0..n {
            for c in 0..n {
                if leq(o[a][b]) && leq(o[b][c]) {
                    assert!(leq(o[a][c]), "a<=b and b<=c imply a<=c");
                }
                if geq(o[a][b]) && geq(o[b][c]) {
                    assert!(geq(o[a][c]), "a>=b and b>=c imply a>=c");
                }
            }
        }
    }

    // Equal values give the same sign of every tested polynomial.
    let qs: Vec<UnivariatePolynomial> = vec![
        uv_ints(&[0, 1]),        // x
        uv_ints(&[-1, 1]),       // x - 1
        uv_ints(&[-2, 0, 1]),    // x^2 - 2
        uv_ints(&[-3, 0, 1]),    // x^2 - 3
        uv_ints(&[-2, 0, 0, 1]), // x^3 - 2
        uv_ints(&[-5, 2]),       // 2x - 5
        uv_ints(&[2, 1]),        // x + 2
        uv_ints(&[-1, 0, 1]),    // x^2 - 1
        uv_ints(&[5]),           // constant 5
        uv_ints(&[1, 0, 1]),     // x^2 + 1
    ];
    for a in 0..n {
        for b in (a + 1)..n {
            if o[a][b] != Ordering::Equal {
                continue;
            }
            for q in &qs {
                let sa = sign_at(&control, &budget, &values[a], q).expect("sign");
                let sb = sign_at(&control, &budget, &values[b], q).expect("sign");
                assert_eq!(sa, sb, "equal values agree on the sign of every polynomial");
            }
        }
    }
}

/// A rational root is a value like any other, and both the interval form and
/// a different polynomial form name the same number.
#[test]
fn rational_root_is_a_value_and_both_forms_compare_equal() {
    let control = control();
    let budget = generous();
    // 1/2 via three different defining polynomials and intervals.
    let a = value_of(&uv_ints(&[-1, 2]), 0, "0", "1"); // 2x - 1
    let b = value_of(&uv_ints(&[-2, 4]), 0, "1/3", "2/3"); // 4x - 2, narrower
    let c = value_of(&uv_ints(&[-3, 5, 2]), 1, "0", "1"); // (2x-1)(x+3)
    assert_eq!(
        compare(&control, &budget, &a, &b).expect("compare"),
        Ordering::Equal
    );
    assert_eq!(
        compare(&control, &budget, &a, &c).expect("compare"),
        Ordering::Equal
    );
    assert_eq!(
        compare(&control, &budget, &b, &c).expect("compare"),
        Ordering::Equal
    );
    // The rational root is ordered against irrational values exactly.
    let sqrt2 = value_of(&uv_ints(&[-2, 0, 1]), 1, "1", "2");
    assert_eq!(
        compare(&control, &budget, &a, &sqrt2).expect("compare"),
        Ordering::Less
    );
    // The sign at the rational root is decided exactly, zero included.
    assert_eq!(
        sign_at(&control, &budget, &a, &uv_ints(&[-1, 2])).expect("sign"),
        0
    );
    assert_eq!(
        sign_at(&control, &budget, &a, &uv_ints(&[0, 1])).expect("sign"),
        1
    );
    assert_eq!(
        sign_at(&control, &budget, &a, &uv_ints(&[-3, 1])).expect("sign"),
        -1
    );
}

/// Zero is decided algebraically: the value's root is a root of the polynomial
/// iff it is a root of the gcd, confined to the value's interval so a shared
/// root elsewhere never counts.
#[test]
fn zero_is_decided_by_the_shared_root_in_the_interval() {
    let control = control();
    let budget = generous();
    // p = (x-1)(x-3)(x-5): roots 1, 3, 5. Two test polynomials that each share
    // one root with p, so their gcd with p has two real roots; which of those is
    // the value's root is decided by the value's interval, not by the gcd alone.
    let p = uv_ints(&[-15, 23, -9, 1]);
    let q1 = uv_ints(&[5, -6, 1]); // (x-1)(x-5): vanishes at 1 and 5
    let q2 = uv_ints(&[15, -8, 1]); // (x-3)(x-5): vanishes at 3 and 5
    let r1 = value_of(&p, 0, "0", "2"); // root 1
    let r3 = value_of(&p, 1, "2", "4"); // root 3
    let r5 = value_of(&p, 2, "4", "6"); // root 5
                                        // q1 vanishes at 1 and 5; the value's root decides which counts.
    assert_eq!(sign_at(&control, &budget, &r1, &q1).expect("sign"), 0);
    assert_eq!(sign_at(&control, &budget, &r5, &q1).expect("sign"), 0);
    // root 3 is not a root of q1, even though q1's gcd with p shares two roots.
    assert_eq!(sign_at(&control, &budget, &r3, &q1).expect("sign"), -1);
    // q2 vanishes at 3 and 5; same story, mirrored.
    assert_eq!(sign_at(&control, &budget, &r3, &q2).expect("sign"), 0);
    assert_eq!(sign_at(&control, &budget, &r5, &q2).expect("sign"), 0);
    assert_eq!(sign_at(&control, &budget, &r1, &q2).expect("sign"), 1);
}
