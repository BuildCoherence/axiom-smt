//! Tests for the resultant and discriminant: the independent Sylvester-matrix
//! reference (cofactor for small sizes, fraction-free Bareiss above), a seeded
//! corpus, the closed forms, the named cases, and the specialization property.

use super::*;
use crate::check_control::CheckControl;
use crate::exact::polynomial::{PolyBudget, Polynomial, View};
use crate::exact::ExactRational;
use crate::query::CheckLimits;
use rug::Rational;
use std::collections::BTreeMap;

mod budgets;
mod vectors;

#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
struct Vv(u32);

fn vv(n: u32) -> Vv {
    Vv(n)
}

/// A deterministic splitmix64 PRNG.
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

fn b_c() -> (PolyBudget, CheckControl) {
    (budget(), ctrl())
}

fn rat(n: i128, d: u64) -> ExactRational {
    ExactRational::from_rug(Rational::from((
        rug::Integer::from(n),
        rug::Integer::from(d),
    )))
}

fn irat(n: i128) -> ExactRational {
    rat(n, 1)
}

/// Build a polynomial from (integer coefficient, monomial) terms.
fn ipoly(terms: &[(i128, Vec<(Vv, u32)>)]) -> Polynomial<Vv> {
    let (b, c) = b_c();
    let raw: Vec<(ExactRational, Vec<(Vv, u32)>)> = terms
        .iter()
        .map(|&(n, ref e)| (irat(n), e.clone()))
        .collect();
    Polynomial::from_terms(&raw, &b, &c).expect("polynomial construction")
}

/// Build a polynomial from (rational coefficient, monomial) terms.
fn rpoly(terms: &[(ExactRational, Vec<(Vv, u32)>)]) -> Polynomial<Vv> {
    let (b, c) = b_c();
    let raw: Vec<(ExactRational, Vec<(Vv, u32)>)> = terms
        .iter()
        .map(|(n, ref e)| (n.clone(), e.clone()))
        .collect();
    Polynomial::from_terms(&raw, &b, &c).expect("polynomial construction")
}

fn zero() -> Polynomial<Vv> {
    ipoly(&[])
}

fn one() -> Polynomial<Vv> {
    ipoly(&[(1, vec![])])
}

fn xcoeff(view: &View<Vv>, e: u32, b: &PolyBudget, c: &CheckControl) -> Polynomial<Vv> {
    for (exp, coeff) in view.coefficients() {
        if *exp == e {
            return coeff.clone();
        }
    }
    Polynomial::from_terms(&[], b, c).expect("zero")
}

/// The Sylvester matrix of `f` and `g` in `x`: `(deg f + deg g)` by the same,
/// entries polynomials in the other variables.
fn sylvester(
    f: &Polynomial<Vv>,
    g: &Polynomial<Vv>,
    x: Vv,
    b: &PolyBudget,
    c: &CheckControl,
) -> Vec<Vec<Polynomial<Vv>>> {
    let fv = f.view(x, b, c).expect("view f");
    let gv = g.view(x, b, c).expect("view g");
    let m = fv.degree() as usize;
    let n = gv.degree() as usize;
    let fcoeff: Vec<Polynomial<Vv>> = (0..=m as u32).map(|e| xcoeff(&fv, e, b, c)).collect();
    let gcoeff: Vec<Polynomial<Vv>> = (0..=n as u32).map(|e| xcoeff(&gv, e, b, c)).collect();
    let size = m + n;
    let mut mat = vec![vec![Polynomial::from_terms(&[], b, c).expect("z"); size]; size];
    for i in 0..n {
        for e in 0..=m as u32 {
            mat[i][i + m - e as usize] = fcoeff[e as usize].clone();
        }
    }
    for i in 0..m {
        for e in 0..=n as u32 {
            mat[n + i][i + n - e as usize] = gcoeff[e as usize].clone();
        }
    }
    mat
}

/// The determinant by cofactor expansion along the first row. Division-free.
fn det_cofactor(mat: &[Vec<Polynomial<Vv>>], b: &PolyBudget, c: &CheckControl) -> Polynomial<Vv> {
    let n = mat.len();
    if n == 0 {
        return one();
    }
    if n == 1 {
        return mat[0][0].clone();
    }
    let mut total = zero();
    for j in 0..n {
        let mut minor = Vec::new();
        for row in mat.iter().skip(1) {
            minor.push(
                row.iter()
                    .enumerate()
                    .filter(|(k, _)| *k != j)
                    .map(|(_, v)| v.clone())
                    .collect(),
            );
        }
        let det = det_cofactor(&minor, b, c);
        let term = mat[0][j].multiply(&det, b, c).expect("multiply");
        if j % 2 == 1 {
            total = total.subtract(&term, b, c).expect("subtract");
        } else {
            total = total.add(&term, b, c).expect("add");
        }
    }
    total
}

/// The determinant by fraction-free Bareiss elimination, pivoting on the leading
/// entries and dividing by the previous pivot exactly.
fn det_bareiss(mat: &[Vec<Polynomial<Vv>>], b: &PolyBudget, c: &CheckControl) -> Polynomial<Vv> {
    let n = mat.len();
    if n == 0 {
        return one();
    }
    if n == 1 {
        return mat[0][0].clone();
    }
    let mut a = mat.to_vec();
    let mut prev = one();
    let mut sign_neg = false;
    for k in 0..n - 1 {
        if a[k][k].is_zero() {
            let pivot = (k + 1..n).find(|&i| !a[i][k].is_zero());
            match pivot {
                Some(i) => {
                    a.swap(k, i);
                    sign_neg = !sign_neg;
                }
                None => return zero(),
            }
        }
        for i in (k + 1)..n {
            for j in (k + 1)..n {
                let prod = a[i][j].multiply(&a[k][k], b, c).expect("multiply");
                let prod2 = a[i][k].multiply(&a[k][j], b, c).expect("multiply");
                let diff = prod.subtract(&prod2, b, c).expect("subtract");
                a[i][j] = if k == 0 {
                    diff
                } else {
                    diff.exact_division(&prev, vv(0), b, c)
                        .expect("bareiss division")
                };
            }
        }
        prev = a[k][k].clone();
    }
    let mut res = a[n - 1][n - 1].clone();
    if sign_neg {
        res = res.negate();
    }
    res
}

/// The independent reference: the Sylvester determinant, by cofactor for size at
/// most five and by Bareiss above.
fn reference(f: &Polynomial<Vv>, g: &Polynomial<Vv>, x: Vv) -> Polynomial<Vv> {
    let (b, c) = b_c();
    let mat = sylvester(f, g, x, &b, &c);
    if mat.len() <= 5 {
        det_cofactor(&mat, &b, &c)
    } else {
        det_bareiss(&mat, &b, &c)
    }
}

/// A random sparse polynomial with a nonzero leading term in `x`, `nv` other
/// variables and degree `deg` in `x`.
fn rand_poly(rng: &mut Rng, nv: usize, deg: u32) -> Polynomial<Vv> {
    let x = vv(0);
    let lc = irat(1 + rng.below(3) as i128);
    let mut lc_monomial = vec![(x, deg)];
    for k in 0..nv {
        if rng.below(2) == 1 {
            lc_monomial.push((vv(1 + k as u32), 1));
        }
    }
    let mut terms = vec![(lc, lc_monomial)];
    for e in 0..deg {
        if rng.below(3) == 2 {
            continue;
        }
        let mut mono = vec![(x, e)];
        for k in 0..nv {
            if rng.below(2) == 1 {
                mono.push((vv(1 + k as u32), 1));
            }
        }
        let coeff = (rng.below(7) as i128) - 3;
        if coeff != 0 {
            terms.push((irat(coeff), mono));
        }
    }
    rpoly(&terms)
}

/// A random roughly-300-digit integer (about 1024 bits) as a rational.
fn big_coeff(rng: &mut Rng) -> ExactRational {
    let mut r = rug::Integer::from(0u64);
    for _ in 0..16 {
        r *= rug::Integer::from(u64::MAX) + 1;
        r += rug::Integer::from(rng.next());
    }
    if rng.below(2) == 1 {
        r = -r;
    }
    ExactRational::from_rug(Rational::from((r, rug::Integer::from(1u64))))
}

fn rand_big_poly(rng: &mut Rng, nv: usize, deg: u32) -> Polynomial<Vv> {
    let x = vv(0);
    let mut terms = Vec::new();
    for e in 0..=deg {
        let mut mono = Vec::new();
        for k in 0..nv {
            if rng.below(2) == 1 {
                mono.push((vv(1 + k as u32), 1));
            }
        }
        if e > 0 {
            mono.push((x, e));
        }
        let big = big_coeff(rng);
        if big != irat(0) {
            terms.push((big, mono));
        }
    }
    rpoly(&terms)
}

fn gen_generic(rng: &mut Rng) -> (Polynomial<Vv>, Polynomial<Vv>) {
    let nv = rng.below(3) as usize;
    let m = rng.below(5) as u32;
    let n = rng.below(5) as u32;
    (rand_poly(rng, nv, m), rand_poly(rng, nv, n))
}

fn gen_big(rng: &mut Rng) -> (Polynomial<Vv>, Polynomial<Vv>) {
    let nv = rng.below(2) as usize;
    let m = rng.below(3) as u32;
    let n = rng.below(3) as u32;
    (rand_big_poly(rng, nv, m), rand_big_poly(rng, nv, n))
}

fn gen_common_factor(rng: &mut Rng) -> (Polynomial<Vv>, Polynomial<Vv>) {
    let nv = rng.below(3) as usize;
    let hd = 1 + rng.below(3) as u32;
    let h = rand_poly(rng, nv, hd);
    let f1d = 1 + rng.below(3) as u32;
    let f1 = rand_poly(rng, nv, f1d);
    let g1d = 1 + rng.below(3) as u32;
    let g1 = rand_poly(rng, nv, g1d);
    let (b, c) = b_c();
    let f = h.multiply(&f1, &b, &c).expect("multiply");
    let g = h.multiply(&g1, &b, &c).expect("multiply");
    (f, g)
}

fn gen_lc_vanishes(rng: &mut Rng) -> (Polynomial<Vv>, Polynomial<Vv>) {
    let x = vv(0);
    let y = vv(1);
    let n = 1 + rng.below(3) as u32;
    let mut gterms = vec![(irat(1), vec![(y, 1), (x, n)]), (irat(-1), vec![(x, n)])];
    for e in 0..n {
        let coeff = (rng.below(5) as i128) - 2;
        if coeff != 0 {
            gterms.push((irat(coeff), vec![(x, e)]));
        }
    }
    let g = rpoly(&gterms);
    let fd = 1 + rng.below(3) as u32;
    let f = rand_poly(rng, 1, fd);
    (f, g)
}

fn gen_pair(rng: &mut Rng, i: usize) -> (Polynomial<Vv>, Polynomial<Vv>) {
    match i {
        0..=459 => gen_generic(rng),
        460..=499 => gen_big(rng),
        500..=559 => gen_common_factor(rng),
        _ => gen_lc_vanishes(rng),
    }
}

#[test]
fn resultant_matches_sylvester_reference_on_corpus() {
    let mut rng = Rng::new(0x00C0_FFEE_1234_5678);
    let x = vv(0);
    let pairs = 620;
    for i in 0..pairs {
        let (f, g) = gen_pair(&mut rng, i);
        let prod = resultant(&f, &g, x, &budget(), &ctrl()).expect("resultant");
        let refv = reference(&f, &g, x);
        assert_eq!(prod, refv, "corpus pair {}", i);
    }
}

#[test]
fn resultant_root_products() {
    let mut rng = Rng::new(0xABCD_EF00_1234);
    let x = vv(0);
    for _ in 0..200 {
        let ma = 1 + rng.below(3) as u32;
        let mb = 1 + rng.below(3) as u32;
        let a = irat(1 + rng.below(3) as i128);
        let blead = irat(1 + rng.below(3) as i128);
        let roots_a: Vec<ExactRational> =
            (0..ma).map(|_| rat(rng.below(9) as i128 - 4, 2)).collect();
        let roots_b: Vec<ExactRational> =
            (0..mb).map(|_| rat(rng.below(9) as i128 - 4, 2)).collect();
        let f = univariate_from_roots(&a, &roots_a, x);
        let g = univariate_from_roots(&blead, &roots_b, x);
        let got = resultant(&f, &g, x, &budget(), &ctrl()).expect("resultant");
        let mut expected = Rational::from(1i64);
        for _ in 0..mb {
            expected *= a.to_rug();
        }
        for _ in 0..ma {
            expected *= blead.to_rug();
        }
        for ra in &roots_a {
            for rb in &roots_b {
                expected *= ra.to_rug() - rb.to_rug();
            }
        }
        assert_eq!(got.constant_value().expect("constant").to_rug(), expected);
    }
}

fn univariate_from_roots(
    leading: &ExactRational,
    roots: &[ExactRational],
    x: Vv,
) -> Polynomial<Vv> {
    let mut p = rpoly(&[(leading.clone(), vec![])]);
    for r in roots {
        let factor = rpoly(&[(irat(1), vec![(x, 1)]), (r.neg(), vec![])]);
        p = p.multiply(&factor, &budget(), &ctrl()).expect("multiply");
    }
    p
}

#[test]
fn resultant_linear_shift_is_evaluation() {
    let mut rng = Rng::new(0x1122_3344_5566);
    let x = vv(0);
    for _ in 0..120 {
        let nv = rng.below(3) as usize;
        let c = rat(rng.below(11) as i128 - 5, 2);
        let gd = rng.below(5) as u32;
        let g = rand_poly(&mut rng, nv, gd);
        let f = rpoly(&[(irat(1), vec![(x, 1)]), (c.neg(), vec![])]);
        let got = resultant(&f, &g, x, &budget(), &ctrl()).expect("resultant");
        let expected = g.substitute(x, &c, &budget(), &ctrl()).expect("substitute");
        assert_eq!(got, expected);
    }
}

#[test]
fn resultant_is_multiplicative_in_second_operand() {
    let mut rng = Rng::new(0x5566_7788_99AA);
    let x = vv(0);
    for _ in 0..120 {
        let nv = rng.below(3) as usize;
        let fd = rng.below(5) as u32;
        let f = rand_poly(&mut rng, nv, fd);
        let gd = rng.below(4) as u32;
        let g = rand_poly(&mut rng, nv, gd);
        let hd = rng.below(4) as u32;
        let h = rand_poly(&mut rng, nv, hd);
        let gh = g.multiply(&h, &budget(), &ctrl()).expect("multiply");
        let got = resultant(&f, &gh, x, &budget(), &ctrl()).expect("resultant");
        let rg = resultant(&f, &g, x, &budget(), &ctrl()).expect("resultant of g");
        let rh = resultant(&f, &h, x, &budget(), &ctrl()).expect("resultant of h");
        let expected = rg.multiply(&rh, &budget(), &ctrl()).expect("multiply");
        assert_eq!(got, expected);
    }
}

#[test]
fn resultant_zero_exactly_with_a_common_factor() {
    let mut rng = Rng::new(0x99AA_BBCC_DDEE);
    let x = vv(0);
    for _ in 0..60 {
        let (f, g) = gen_common_factor(&mut rng);
        let got = resultant(&f, &g, x, &budget(), &ctrl()).expect("resultant");
        assert!(
            got.is_zero(),
            "common factor pair must give a zero resultant"
        );
    }
    for _ in 0..60 {
        let f = univariate_from_roots(&irat(1), &[rat(1, 1), rat(2, 1), rat(3, 1)], x);
        let g = univariate_from_roots(&irat(1), &[rat(4, 1), rat(5, 1)], x);
        let got = resultant(&f, &g, x, &budget(), &ctrl()).expect("resultant");
        assert!(!got.is_zero(), "coprime pair must give a nonzero resultant");
    }
}

#[test]
fn resultant_with_a_constant_is_a_power() {
    let x = vv(0);
    let y = vv(1);
    // res(c, g) = c ^ deg(g): c a nonzero constant in x, g of degree 2 in x.
    let c = ipoly(&[(3, vec![(y, 1)])]);
    let g = ipoly(&[(1, vec![(x, 2)]), (1, vec![(x, 1)]), (-6, vec![])]);
    let res = resultant(&c, &g, x, &budget(), &ctrl()).expect("resultant");
    assert_eq!(res, ipoly(&[(9, vec![(y, 2)])]), "res(c, g) is c ^ deg(g)");
    // res(f, c) = c ^ deg(f): f degree 3 in x, c = 2.
    let f = ipoly(&[(1, vec![(x, 3)]), (1, vec![])]);
    let two = ipoly(&[(2, vec![])]);
    let res2 = resultant(&f, &two, x, &budget(), &ctrl()).expect("resultant");
    assert_eq!(res2, ipoly(&[(8, vec![])]), "res(f, c) is c ^ deg(f)");
}

#[test]
fn resultant_zero_operand_conventions() {
    let x = vv(0);
    let y = vv(1);
    let z0 = zero();
    assert_eq!(
        resultant(&z0, &z0, x, &budget(), &ctrl()).expect("res(0,0)"),
        z0
    );
    let c = ipoly(&[(5, vec![(y, 1)])]);
    let one = one();
    assert_eq!(
        resultant(&z0, &c, x, &budget(), &ctrl()).expect("res(0,c)"),
        one
    );
    assert_eq!(
        resultant(&c, &z0, x, &budget(), &ctrl()).expect("res(c,0)"),
        one
    );
    let g = ipoly(&[(1, vec![(x, 1)]), (1, vec![])]);
    assert_eq!(
        resultant(&z0, &g, x, &budget(), &ctrl()).expect("res(0,g)"),
        z0
    );
    assert_eq!(
        resultant(&g, &z0, x, &budget(), &ctrl()).expect("res(g,0)"),
        z0
    );
}

#[test]
fn discriminant_of_the_quadratic_is_b_squared_minus_four_c() {
    let x = vv(0);
    let y = vv(1);
    let z = vv(2);
    let f = ipoly(&[
        (1, vec![(x, 2)]),
        (1, vec![(x, 1), (y, 1)]),
        (1, vec![(z, 1)]),
    ]);
    let d = discriminant(&f, x, &budget(), &ctrl()).expect("discriminant");
    let expected = ipoly(&[(1, vec![(y, 2)]), (-4, vec![(z, 1)])]);
    assert_eq!(d, expected);
}

#[test]
fn discriminant_of_the_cubic_is_negative_four_p_cubed_minus_27_q_squared() {
    let x = vv(0);
    let y = vv(1);
    let z = vv(2);
    let f = ipoly(&[
        (1, vec![(x, 3)]),
        (1, vec![(x, 1), (y, 1)]),
        (1, vec![(z, 1)]),
    ]);
    let d = discriminant(&f, x, &budget(), &ctrl()).expect("discriminant");
    let expected = ipoly(&[(-4, vec![(y, 3)]), (-27, vec![(z, 2)])]);
    assert_eq!(d, expected);
}

#[test]
fn discriminant_is_zero_with_a_repeated_root() {
    let x = vv(0);
    // (x - 1)^2 (x + 2) = x^3 - 3x + 2.
    let f = ipoly(&[(1, vec![(x, 3)]), (-3, vec![(x, 1)]), (2, vec![])]);
    let d = discriminant(&f, x, &budget(), &ctrl()).expect("discriminant");
    assert!(d.is_zero());
}

#[test]
fn circle_and_line_eliminate_y() {
    let x = vv(0);
    let y = vv(1);
    let f = ipoly(&[(1, vec![(x, 2)]), (1, vec![(y, 2)]), (-5, vec![])]);
    let g = ipoly(&[(1, vec![(x, 1)]), (-1, vec![(y, 1)]), (-1, vec![])]);
    let res = resultant(&f, &g, y, &budget(), &ctrl()).expect("resultant");
    assert_eq!(res.degree_in(x), 2);
    let at = |val: i128| {
        let mut assign = BTreeMap::new();
        assign.insert(x, irat(val));
        res.evaluate(&assign, &budget(), &ctrl()).expect("evaluate")
    };
    assert!(at(2) == irat(0), "x = 2 is a root");
    assert!(at(-1) == irat(0), "x = -1 is a root");
    assert!(at(0) != irat(0), "x = 0 is not a root");
}

#[test]
fn heavy_linear_resultant_is_exact() {
    let x = vv(0);
    let mut big = rug::Integer::from(1u64);
    for _ in 0..256 {
        big *= rug::Integer::from(2u64);
    }
    let big_rat = ExactRational::from_rug(Rational::from((big.clone(), rug::Integer::from(1u64))));
    let f = rpoly(&[(big_rat.clone(), vec![(x, 1)]), (irat(-1), vec![])]);
    let g = rpoly(&[(big_rat.clone(), vec![(x, 1)]), (irat(-2), vec![])]);
    let res = resultant(&f, &g, x, &budget(), &ctrl()).expect("resultant");
    let expected = Rational::from((-big.clone(), rug::Integer::from(1u64)));
    assert_eq!(res.constant_value().expect("constant").to_rug(), expected);
}

#[test]
fn resultant_specializes_to_the_substituted_resultant() {
    let mut rng = Rng::new(0xDEAD_BEEF_0F0F);
    let x = vv(0);
    let mut checks = 0u32;
    while checks < 300 {
        let nv = 1 + rng.below(2) as usize;
        let fd = rng.below(3) as u32 + 1;
        let f = rand_poly(&mut rng, nv, fd);
        let gd = rng.below(3) as u32 + 1;
        let g = rand_poly(&mut rng, nv, gd);
        let mut assign = BTreeMap::new();
        let mut values = Vec::new();
        for k in 0..nv {
            let val = rat(rng.below(7) as i128 - 3, 2);
            values.push((vv(1 + k as u32), val.clone()));
            assign.insert(vv(1 + k as u32), val);
        }
        let fs = f
            .substitute_many(&values, &budget(), &ctrl())
            .expect("substitute f");
        let gs = g
            .substitute_many(&values, &budget(), &ctrl())
            .expect("substitute g");
        if fs.degree_in(x) != fd || gs.degree_in(x) != gd {
            continue;
        }
        let res_sub = resultant(&fs, &gs, x, &budget(), &ctrl()).expect("resultant");
        let r = resultant(&f, &g, x, &budget(), &ctrl()).expect("resultant");
        let r_sub = r.evaluate(&assign, &budget(), &ctrl()).expect("evaluate");
        assert_eq!(res_sub.constant_value().expect("constant"), r_sub);
        checks += 1;
    }
}
