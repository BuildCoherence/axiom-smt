//! A seeded corpus of products of known factors: the count, the isolators,
//! the refinement, and the square-free part must all hold.

use super::{assert_isolation, control, generous, is_zero};
use crate::engine::num::univariate::{
    gcd, isolate, real_root_count, refine, square_free_part, RPoly,
};
use crate::exact::algebraic::UnivariatePolynomial;
use crate::exact::{ExactInteger, ExactRational};

const CORPUS: usize = 40;
const SEED: u64 = 20261013;

/// Splitmix64: a deterministic seed stream, no dependency.
struct Rng {
    state: u64,
}

impl Rng {
    fn new(seed: u64) -> Self {
        Self { state: seed }
    }

    fn next(&mut self) -> u64 {
        self.state = self.state.wrapping_add(0x9E3779B97F4A7C15);
        let mut z = self.state;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58476D1CE4E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D049BB133111EB);
        z ^ (z >> 31)
    }

    fn pick(&mut self, count: usize) -> usize {
        (self.next() % count as u64) as usize
    }
}

enum Factor {
    Linear(i64, u64),
    X2MinusK(u32),
    X2Plus1,
    Cubic(usize),
}

/// Known distinct real-root counts of the cubics, in selection order:
/// x^3 - 2x (3), x^3 - x (3), x^3 + 1 (1), x^3 + x (1),
/// x^3 - 2x^2 - x + 2 (3).
const CUBIC_ROOTS: [usize; 5] = [3, 3, 1, 1, 3];

const CUBIC_RATIONAL_ROOTS: [&[(i64, u64)]; 5] = [
    &[(0, 1)],
    &[(0, 1), (1, 1), (-1, 1)],
    &[(-1, 1)],
    &[(0, 1)],
    &[(1, 1), (-1, 1), (2, 1)],
];

const CUBIC_SQRT_ROOTS: [&[u32]; 5] = [&[2], &[], &[], &[], &[]];

fn factor_coeffs(factor: &Factor) -> Vec<i64> {
    match factor {
        Factor::Linear(a, b) => vec![-*a, *b as i64],
        Factor::X2MinusK(k) => vec![0i64 - *k as i64, 0, 1],
        Factor::X2Plus1 => vec![1, 0, 1],
        Factor::Cubic(0) => vec![0, -2, 0, 1],
        Factor::Cubic(1) => vec![0, -1, 0, 1],
        Factor::Cubic(2) => vec![1, 0, 0, 1],
        Factor::Cubic(3) => vec![0, 1, 0, 1],
        Factor::Cubic(4) => vec![2, -1, -2, 1],
        _ => panic!("unknown cubic"),
    }
}

fn factor_rpoly(factor: &Factor) -> RPoly {
    RPoly::from_coeffs(
        factor_coeffs(factor)
            .into_iter()
            .rev()
            .map(ExactInteger::from)
            .map(ExactRational::from_integer)
            .collect(),
    )
}

fn factor_real_roots(factor: &Factor) -> usize {
    match factor {
        Factor::Linear(..) => 1,
        Factor::X2MinusK(..) => 2,
        Factor::X2Plus1 => 0,
        Factor::Cubic(i) => CUBIC_ROOTS[*i],
    }
}

fn gcd_i64(mut a: i64, mut b: i64) -> i64 {
    a = a.abs();
    b = b.abs();
    while b != 0 {
        (a, b) = (b, a % b);
    }
    a
}

fn rational_key(a: i64, b: u64) -> (i64, u64) {
    if a == 0 {
        return (0, 1);
    }
    let g = gcd_i64(a, b as i64);
    (a / g, (b / g as u64))
}

/// Whether the factor's real roots collide with the already-chosen factors.
fn collides(
    factor: &Factor,
    rational_roots: &[(i64, u64)],
    sqrt_roots: &[u32],
    used: &[Factor],
) -> bool {
    match factor {
        Factor::Linear(a, b) => {
            let key = rational_key(*a, *b);
            rational_roots.contains(&key)
                || used.iter().any(
                    |other| matches!(other, Factor::Linear(x, y) if rational_key(*x, *y) == key),
                )
        }
        Factor::X2MinusK(k) => {
            if sqrt_roots.contains(k) {
                return true;
            }
            let root = *k as i64;
            if let Some(sqrt) = (0..=root).find(|x| x * x == root) {
                if rational_roots.contains(&(sqrt, 1)) || rational_roots.contains(&(-sqrt, 1)) {
                    return true;
                }
            }
            used.iter().any(|other| {
                if let Factor::Cubic(i) = other {
                    CUBIC_SQRT_ROOTS[*i].contains(k)
                } else {
                    false
                }
            })
        }
        Factor::X2Plus1 => false,
        Factor::Cubic(i) => {
            CUBIC_RATIONAL_ROOTS[*i]
                .iter()
                .any(|root| rational_roots.contains(root))
                || used
                    .iter()
                    .any(|other| matches!(other, Factor::Cubic(j) if j == i))
                || CUBIC_SQRT_ROOTS[*i].iter().any(|s| sqrt_roots.contains(s))
        }
    }
}

fn build_product(rng: &mut Rng) -> (UnivariatePolynomial, usize) {
    let factor_count = 2 + rng.pick(3);
    let mut used: Vec<Factor> = Vec::new();
    let mut rational_roots: Vec<(i64, u64)> = Vec::new();
    let mut sqrt_roots: Vec<u32> = Vec::new();
    for _ in 0..factor_count {
        for _attempt in 0..64 {
            let kind = rng.pick(4);
            let candidate = match kind {
                0 => {
                    let a = -9 + rng.pick(19) as i64;
                    let b = 2 + rng.pick(4) as u64;
                    Factor::Linear(a, b)
                }
                1 => Factor::X2MinusK(1 + rng.pick(30) as u32),
                2 => Factor::X2Plus1,
                _ => Factor::Cubic(rng.pick(5)),
            };
            if !collides(&candidate, &rational_roots, &sqrt_roots, &used) {
                match &candidate {
                    Factor::Linear(a, b) => rational_roots.push(rational_key(*a, *b)),
                    Factor::X2MinusK(k) => {
                        let root = *k as i64;
                        match (0..=root).find(|x| x * x == root) {
                            Some(square) => {
                                for r in [square, -square] {
                                    if !rational_roots.contains(&(r, 1)) {
                                        rational_roots.push((r, 1));
                                    }
                                }
                            }
                            None => sqrt_roots.push(*k),
                        }
                    }
                    Factor::Cubic(i) => {
                        for root in CUBIC_RATIONAL_ROOTS[*i] {
                            if !rational_roots.contains(root) {
                                rational_roots.push(*root);
                            }
                        }
                        for sqrt in CUBIC_SQRT_ROOTS[*i] {
                            if !sqrt_roots.contains(sqrt) {
                                sqrt_roots.push(*sqrt);
                            }
                        }
                    }
                    Factor::X2Plus1 => {}
                }
                used.push(candidate);
                break;
            }
        }
    }
    let mut poly = RPoly::zero();
    let mut known = 0usize;
    for factor in &used {
        let factor_poly = factor_rpoly(factor);
        poly = if poly.is_zero() {
            factor_poly
        } else {
            poly.mul(&factor_poly)
        };
        known += factor_real_roots(factor);
    }
    let as_univariate = poly.to_univariate().expect("integer product");
    assert_eq!(used.len(), factor_count, "every slot filled");
    (as_univariate, known)
}

#[test]
fn seeded_corpus_holds_every_guarantee() {
    let mut rng = Rng::new(SEED);
    let control = control();
    let budget = generous();
    let width = ExactRational::new(ExactInteger::from(1), ExactInteger::from(2).pow(64))
        .expect("width 2^-64");
    let mut checked = 0usize;
    for _ in 0..CORPUS {
        let (p, known) = build_product(&mut rng);
        checked += 1;
        assert_eq!(
            real_root_count(&control, &budget, &p).expect("count"),
            known,
            "known distinct real-root count"
        );
        let claims = isolate(&control, &budget, &p).expect("isolation");
        assert_isolation(&p, &claims, known);
        let mut refined = Vec::new();
        for claim in &claims {
            let next = refine(&control, &budget, claim, &width).expect("refinement");
            assert_eq!(next.selector().root_index(), claim.selector().root_index());
            assert_eq!(next.selector().polynomial(), &p);
            let span = next.interval().high().sub(next.interval().low());
            assert!(
                span.cmp(&width) != std::cmp::Ordering::Greater,
                "refined no wider than 2^-64"
            );
            refined.push(next);
        }
        for (index, claim) in refined.iter().enumerate() {
            let lo = claim.interval().low();
            let hi = claim.interval().high();
            assert!(!is_zero(&RPoly::from_univariate(&p).eval(lo)));
            assert!(!is_zero(&RPoly::from_univariate(&p).eval(hi)));
            assert_eq!(
                crate::engine::num::univariate::real_roots_in(&control, &budget, &p, lo, hi)
                    .expect("count"),
                1
            );
            assert_eq!(claim.selector().root_index(), index);
        }
        for pair in refined.windows(2) {
            assert!(pair[0].interval().high() < pair[1].interval().low());
        }
        let sqf = square_free_part(&control, &budget, &p).expect("square-free part");
        let as_poly = RPoly::from_univariate(&p);
        let as_sqf = RPoly::from_univariate(&sqf);
        let (_, remainder) = RPoly::div_rem(&as_poly, &as_sqf);
        assert!(
            remainder.is_zero(),
            "square-free part divides the polynomial"
        );
        let derivative = as_sqf.derivative();
        let common = gcd(&control, &budget, &as_sqf, &derivative).expect("gcd");
        assert!(
            common.is_nonzero_constant() || common.is_zero(),
            "square-free part has no repeated factor"
        );
    }
    assert_eq!(checked, CORPUS);
}
