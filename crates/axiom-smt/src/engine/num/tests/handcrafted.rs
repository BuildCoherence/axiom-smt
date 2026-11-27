//! By-hand polynomials with the expected values written out.

use super::{assert_isolation, control, evaluate, generous, is_zero, multiplicities, rat, uv};
use crate::engine::num::univariate::{
    isolate, real_root_count, real_roots_in, refine, square_free_decomposition, square_free_part,
};
use crate::exact::algebraic::UnivariatePolynomial;
use crate::exact::{ExactInteger, ExactRational};

#[test]
fn root_of_x() {
    let p = uv(&["0", "1"]);
    let control = control();
    let budget = generous();
    assert_eq!(real_root_count(&control, &budget, &p).expect("count"), 1);
    let claims = isolate(&control, &budget, &p).expect("isolation");
    assert_isolation(&p, &claims, 1);
    let zero = rat("0");
    assert!(claims[0].interval().low() < &zero);
    assert!(&zero < claims[0].interval().high());
    assert_eq!(
        square_free_part(&control, &budget, &p).expect("square-free part"),
        uv(&["0", "1"])
    );
    assert_eq!(multiplicities(&p), vec![1]);
}

#[test]
fn root_of_2x_minus_1() {
    let p = uv(&["-1", "2"]);
    let control = control();
    let budget = generous();
    assert_eq!(real_root_count(&control, &budget, &p).expect("count"), 1);
    let claims = isolate(&control, &budget, &p).expect("isolation");
    assert_isolation(&p, &claims, 1);
    let half = rat("1/2");
    assert!(is_zero(&evaluate(&p, &half)));
    assert!(claims[0].interval().low() < &half);
    assert!(&half < claims[0].interval().high());
    assert_eq!(
        square_free_part(&control, &budget, &p).expect("square-free part"),
        p
    );
    assert_eq!(multiplicities(&p), vec![1]);
}

#[test]
fn two_irrational_roots_of_x2_minus_2() {
    let p = uv(&["-2", "0", "1"]);
    let control = control();
    let budget = generous();
    assert_eq!(real_root_count(&control, &budget, &p).expect("count"), 2);
    let claims = isolate(&control, &budget, &p).expect("isolation");
    assert_isolation(&p, &claims, 2);
    let zero = rat("0");
    assert!(
        !claims[0].interval().high().cmp(&zero).is_gt(),
        "negative root first"
    );
    assert!(
        claims[1].interval().low().cmp(&zero).is_gt(),
        "positive root second"
    );
    assert_eq!(
        real_roots_in(&control, &budget, &p, &rat("-2"), &rat("2")).expect("count"),
        2
    );
    assert_eq!(
        real_roots_in(&control, &budget, &p, &rat("1"), &rat("2")).expect("count"),
        1
    );
    assert_eq!(
        square_free_part(&control, &budget, &p).expect("square-free part"),
        p
    );
    assert_eq!(multiplicities(&p), vec![1, 1]);
    let width =
        ExactRational::new(ExactInteger::from(1), ExactInteger::from(2).pow(10)).expect("width");
    let refined = refine(&control, &budget, &claims[1], &width).expect("refinement");
    assert_eq!(refined.selector().root_index(), 1);
    assert!(refined.interval().high().sub(refined.interval().low()) <= width);
    assert_eq!(
        real_roots_in(
            &control,
            &budget,
            &p,
            refined.interval().low(),
            refined.interval().high()
        )
        .expect("count"),
        1,
        "refined interval holds the root"
    );
    assert!(!is_zero(&evaluate(&p, refined.interval().low())));
    assert!(!is_zero(&evaluate(&p, refined.interval().high())));
    let one = rat("1");
    let two = rat("2");
    assert!(
        refined.interval().low() > &one,
        "refined interval still around sqrt 2"
    );
    assert!(refined.interval().high() < &two);
}

#[test]
fn one_real_root_of_x3_minus_2() {
    let p = uv(&["-2", "0", "0", "1"]);
    let control = control();
    let budget = generous();
    assert_eq!(real_root_count(&control, &budget, &p).expect("count"), 1);
    let claims = isolate(&control, &budget, &p).expect("isolation");
    assert_isolation(&p, &claims, 1);
    let one = rat("1");
    let two = rat("2");
    assert!(claims[0].interval().low().cmp(&one).is_lt());
    assert!(claims[0].interval().high().cmp(&two).is_gt());
    assert_eq!(
        square_free_part(&control, &budget, &p).expect("square-free part"),
        p
    );
    assert_eq!(multiplicities(&p), vec![1]);
}

#[test]
fn no_real_root_of_x2_plus_1() {
    let p = uv(&["1", "0", "1"]);
    let control = control();
    let budget = generous();
    assert_eq!(real_root_count(&control, &budget, &p).expect("count"), 0);
    assert!(isolate(&control, &budget, &p)
        .expect("isolation")
        .is_empty());
    assert_eq!(
        square_free_part(&control, &budget, &p).expect("square-free part"),
        p
    );
    assert!(multiplicities(&p).is_empty());
}

#[test]
fn repeated_roots_with_multiplicities_3_and_2() {
    // (x - 1)^2 (x + 2)^3 = x^5 + 4x^4 + x^3 - 10x^2 - 4x + 8
    let p = uv(&["8", "-4", "-10", "1", "4", "1"]);
    let control = control();
    let budget = generous();
    assert_eq!(real_root_count(&control, &budget, &p).expect("count"), 2);
    let claims = isolate(&control, &budget, &p).expect("isolation");
    assert_isolation(&p, &claims, 2);
    assert!(is_zero(&evaluate(&p, &rat("-2"))));
    assert!(claims[0].interval().low() < &rat("-2"));
    assert!(&rat("-2") < claims[0].interval().high());
    assert!(is_zero(&evaluate(&p, &rat("1"))));
    assert!(claims[1].interval().low() < &rat("1"));
    assert!(&rat("1") < claims[1].interval().high());
    let factors = square_free_decomposition(&control, &budget, &p).expect("decomposition");
    assert_eq!(factors.len(), 2);
    assert_eq!(factors[0].0, uv(&["2", "1"]));
    assert_eq!(factors[0].1, 3, "multiplicity 3 at the lower root");
    assert_eq!(factors[1].0, uv(&["-1", "1"]));
    assert_eq!(factors[1].1, 2, "multiplicity 2 at the upper root");
    assert_eq!(multiplicities(&p), vec![3, 2]);
    assert_eq!(
        square_free_part(&control, &budget, &p).expect("square-free part"),
        uv(&["-2", "1", "1"]),
        "square-free part is (x + 2)(x - 1)"
    );
}

#[test]
fn four_roots_of_product_of_quadratics() {
    // (x^2 - 2)(x^2 - 3) = x^4 - 5x^2 + 6
    let p = uv(&["6", "0", "-5", "0", "1"]);
    let control = control();
    let budget = generous();
    assert_eq!(real_root_count(&control, &budget, &p).expect("count"), 4);
    let claims = isolate(&control, &budget, &p).expect("isolation");
    assert_isolation(&p, &claims, 4);
    let one = rat("1");
    assert!(claims[0].interval().high() < &one, "-sqrt 3 first");
    assert!(
        !claims[1].interval().high().cmp(&rat("0")).is_gt(),
        "-sqrt 2 second"
    );
    assert!(
        !claims[2].interval().low().cmp(&rat("0")).is_lt(),
        "sqrt 2 third"
    );
    assert!(claims[3].interval().low() > &one, "sqrt 3 fourth");
    assert_eq!(multiplicities(&p), vec![1, 1, 1, 1]);
    let factors = square_free_decomposition(&control, &budget, &p).expect("decomposition");
    assert_eq!(
        factors.len(),
        1,
        "a square-free polynomial is its own multiplicity-1 class"
    );
    assert_eq!(factors[0].0, p);
    assert_eq!(factors[0].1, 1);
    assert_eq!(
        square_free_part(&control, &budget, &p).expect("square-free part"),
        p
    );
}

#[test]
fn two_roots_a_2_pow_256_apart() {
    // (2^256 x - 1)(2^256 x - 2) = 2^512 x^2 - 3 * 2^256 x + 2
    let two_pow_256 = ExactInteger::from(2).pow(256);
    let leading = two_pow_256.mul(&two_pow_256);
    let middle = two_pow_256.mul(&ExactInteger::from(3)).neg();
    let p = UnivariatePolynomial::new(vec![leading, middle, ExactInteger::from(2)])
        .expect("nonzero leading coefficient");
    let control = control();
    let budget = generous();
    assert_eq!(real_root_count(&control, &budget, &p).expect("count"), 2);
    let claims = isolate(&control, &budget, &p).expect("isolation");
    assert_isolation(&p, &claims, 2);
    let r0 = ExactRational::new(ExactInteger::from(1), two_pow_256.clone()).expect("2^-256");
    let r1 = ExactRational::new(ExactInteger::from(2), two_pow_256).expect("2^-255");
    assert!(claims[0].interval().low() < &r0);
    assert!(&r0 < claims[0].interval().high());
    assert!(claims[1].interval().low() < &r1);
    assert!(&r1 < claims[1].interval().high());
    assert_eq!(multiplicities(&p), vec![1, 1]);
}

#[test]
fn root_exactly_at_the_first_midpoint() {
    // x^3 + x: Cauchy bound 2, first midpoint 0, which is the root.
    let p = uv(&["0", "1", "0", "1"]);
    let control = control();
    let budget = generous();
    assert_eq!(real_root_count(&control, &budget, &p).expect("count"), 1);
    let claims = isolate(&control, &budget, &p).expect("isolation");
    assert_isolation(&p, &claims, 1);
    assert_eq!(claims[0].interval().low(), &rat("-1"));
    assert_eq!(claims[0].interval().high(), &rat("1"));
    assert!(is_zero(&evaluate(&p, &rat("0"))));
    assert_eq!(
        real_roots_in(&control, &budget, &p, &rat("-1"), &rat("1")).expect("count"),
        1
    );
}

#[test]
fn two_roots_adjacent_on_the_first_grid() {
    // x(x - 1) = x^2 - x: Cauchy bound 2; the grid points -2, -1, 0, 1, 2
    // carry roots at 0 and 1, adjacent on the first bisection grid.
    let p = uv(&["0", "-1", "1"]);
    let control = control();
    let budget = generous();
    assert_eq!(real_root_count(&control, &budget, &p).expect("count"), 2);
    let claims = isolate(&control, &budget, &p).expect("isolation");
    assert_isolation(&p, &claims, 2);
    assert_eq!(claims[0].interval().low(), &rat("-1"));
    assert_eq!(claims[0].interval().high(), &rat("1/2"));
    assert_eq!(claims[1].interval().low(), &rat("7/8"));
    assert_eq!(claims[1].interval().high(), &rat("2"));
    // The half-open convention: (0, 1] holds the root at 1 and none at 0.
    assert_eq!(
        real_roots_in(&control, &budget, &p, &rat("0"), &rat("1")).expect("count"),
        1
    );
    assert_eq!(
        real_roots_in(&control, &budget, &p, &rat("-1"), &rat("0")).expect("count"),
        1
    );
    assert_eq!(multiplicities(&p), vec![1, 1]);
}

#[test]
fn square_free_part_canonicalizes_a_negative_leading_coefficient() {
    // 2 - x^2: square-free, leading coefficient negative; the part must
    // come back as x^2 - 2, primitive, positive leading coefficient.
    let p = uv(&["2", "0", "-1"]);
    let control = control();
    let budget = generous();
    assert_eq!(real_root_count(&control, &budget, &p).expect("count"), 2);
    assert_eq!(
        square_free_part(&control, &budget, &p).expect("square-free part"),
        uv(&["-2", "0", "1"])
    );
    assert_eq!(
        square_free_decomposition(&control, &budget, &p).expect("decomposition"),
        vec![(uv(&["-2", "0", "1"]), 1)]
    );
}
