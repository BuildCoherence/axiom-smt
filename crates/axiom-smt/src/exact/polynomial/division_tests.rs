//! Tests for the one-variable view and the exact and pseudo division: a round
//! trip through the view, the seeded quotients `(p * q) / q == p`, the typed
//! "does not divide" and "zero divisor" refusals, the rational quotient
//! `2 x / 4`, and the pseudo-division identity on a corpus.

use super::*;
use crate::check_control::CheckControl;
use crate::query::CheckLimits;
use rug::Rational;

#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
struct Var(u32);

fn v(n: u32) -> Var {
    Var(n)
}

struct Rng(u64);

impl Rng {
    fn new(seed: u64) -> Self {
        Self(seed)
    }
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }
    fn below(&mut self, n: u64) -> u64 {
        self.next() % n
    }
}

fn ctrl() -> CheckControl {
    CheckControl::new(&CheckLimits::default())
}

fn budget() -> PolyBudget {
    PolyBudget::generous()
}

fn rat(n: i128, d: u64) -> ExactRational {
    ExactRational::from_rug(Rational::from((
        rug::Integer::from(n),
        rug::Integer::from(d),
    )))
}

fn rpoly(terms: &[(ExactRational, Vec<(Var, u32)>)]) -> Polynomial<Var> {
    Polynomial::from_terms(terms, &budget(), &ctrl()).expect("polynomial construction")
}

fn ipoly(terms: &[(i128, Vec<(Var, u32)>)]) -> Polynomial<Var> {
    let raw: Vec<(ExactRational, Vec<(Var, u32)>)> = terms
        .iter()
        .map(|&(n, ref e)| (rat(n, 1), e.clone()))
        .collect();
    rpoly(&raw)
}

fn zero_poly() -> Polynomial<Var> {
    rpoly(&[])
}

/// A random polynomial with a nonzero leading term of degree `deg` in `x` and
/// `nv` other variables.
fn rand_poly(rng: &mut Rng, nv: usize, deg: u32) -> Polynomial<Var> {
    let x = v(0);
    let lc = rat(1 + rng.below(4) as i128, 1);
    let mut lc_monomial = vec![(x, deg)];
    for k in 0..nv {
        if rng.below(2) == 1 {
            lc_monomial.push((v(1 + k as u32), 1));
        }
    }
    let mut terms = vec![(lc, lc_monomial)];
    for e in 0..deg {
        let mut mono = vec![(x, e)];
        for k in 0..nv {
            if rng.below(2) == 1 {
                mono.push((v(1 + k as u32), 1));
            }
        }
        let coeff = (rng.below(7) as i128) - 3;
        if coeff != 0 {
            terms.push((rat(coeff, 1), mono));
        }
    }
    rpoly(&terms)
}

#[test]
fn view_degree_leading_coefficient_and_round_trip() {
    let x = v(0);
    let y = v(1);
    // f = x^2 y + x y + x + 3 y^2 + 5.
    let f = ipoly(&[
        (1, vec![(x, 2), (y, 1)]),
        (1, vec![(x, 1), (y, 1)]),
        (1, vec![(x, 1)]),
        (3, vec![(y, 2)]),
        (5, vec![]),
    ]);
    let view = f.view(x, &budget(), &ctrl()).expect("view");
    assert_eq!(view.degree(), 2);
    let lc = view.leading_coefficient().expect("leading coefficient");
    assert_eq!(lc, &ipoly(&[(1, vec![(y, 1)])]));
    assert_eq!(
        view.to_polynomial(&budget(), &ctrl()).expect("round trip"),
        f
    );
    // A polynomial constant in x has view degree zero and itself as leading coefficient.
    let g = ipoly(&[(1, vec![(y, 2)]), (3, vec![])]);
    let gv = g.view(x, &budget(), &ctrl()).expect("view");
    assert_eq!(gv.degree(), 0);
    assert_eq!(gv.leading_coefficient().expect("leading coefficient"), &g);
    assert_eq!(gv.to_polynomial(&budget(), &ctrl()).expect("round trip"), g);
}

#[test]
fn exact_division_quotient_is_the_dividend_over_the_divisor() {
    let mut rng = Rng::new(0x51E2_0001);
    let x = v(0);
    for _ in 0..200 {
        let nv = 1 + rng.below(2) as usize;
        let pd = 1 + rng.below(3) as u32;
        let p = rand_poly(&mut rng, nv, pd);
        let qd = 1 + rng.below(3) as u32;
        let q = rand_poly(&mut rng, nv, qd);
        let product = p.multiply(&q, &budget(), &ctrl()).expect("p * q");
        let quotient = product
            .exact_division(&q, x, &budget(), &ctrl())
            .expect("q divides p q");
        assert_eq!(quotient, p, "(p * q) / q must equal p");
    }
}

#[test]
fn exact_division_by_zero_is_typed() {
    let x = v(0);
    let zero = zero_poly();
    let f = ipoly(&[(1, vec![(x, 2)]), (1, vec![])]);
    assert_eq!(
        f.exact_division(&zero, x, &budget(), &ctrl()),
        Err(PolyError::ZeroDivisor)
    );
    assert_eq!(
        zero.exact_division(&zero, x, &budget(), &ctrl()),
        Err(PolyError::ZeroDivisor)
    );
}

#[test]
fn exact_division_coprime_does_not_divide() {
    let mut rng = Rng::new(0x51E2_0002);
    let x = v(0);
    for _ in 0..200 {
        // p = x^2 + c, q = x + d with d^2 + c != 0, so q does not divide p.
        let c = 1 + rng.below(3) as i128;
        let d = rng.below(9) as i128 - 4;
        assert_ne!(d * d + c, 0, "pick a pair that really does not divide");
        let p = ipoly(&[(1, vec![(x, 2)]), (c, vec![])]);
        let q = ipoly(&[(1, vec![(x, 1)]), (d, vec![])]);
        assert_eq!(
            p.exact_division(&q, x, &budget(), &ctrl()),
            Err(PolyError::DoesNotDivide)
        );
    }
}

#[test]
fn exact_division_rational_two_x_over_four() {
    let x = v(0);
    let two_x = ipoly(&[(2, vec![(x, 1)])]);
    let four = ipoly(&[(4, vec![])]);
    let quotient = two_x
        .exact_division(&four, x, &budget(), &ctrl())
        .expect("2 x / 4 is exact over the rationals");
    assert_eq!(
        quotient,
        rpoly(&[(rat(1, 2), vec![(x, 1)])]),
        "2 x / 4 is (1/2) x"
    );
}

#[test]
fn pseudo_division_identity_on_corpus() {
    let mut rng = Rng::new(0x51E2_0003);
    let x = v(0);
    for _ in 0..200 {
        let nv = 1 + rng.below(2) as usize;
        let fd = 2 + rng.below(3) as u32;
        let f = rand_poly(&mut rng, nv, fd);
        let gd = 1 + rng.below(2) as u32;
        let g = rand_poly(&mut rng, nv, gd);
        let n = g.degree_in(x);
        let (q, r, power) = f
            .pseudo_division(&g, x, &budget(), &ctrl())
            .expect("pseudo division");
        let b = g
            .view(x, &budget(), &ctrl())
            .expect("view of g")
            .leading_coefficient()
            .expect("a nonzero g has a leading coefficient")
            .clone();
        // The identity: b ^ power * f == q * g + r, with b the leading coefficient of g.
        let lhs = b
            .power(power, &budget(), &ctrl())
            .expect("b ^ power")
            .multiply(&f, &budget(), &ctrl())
            .expect("b^power * f");
        let rhs = q
            .multiply(&g, &budget(), &ctrl())
            .expect("q * g")
            .add(&r, &budget(), &ctrl())
            .expect("q * g + r");
        assert_eq!(lhs, rhs, "the pseudo-division identity must hold");
        assert!(
            r.is_zero() || r.degree_in(x) < n,
            "the remainder degree must drop below the divisor degree"
        );
    }
}
