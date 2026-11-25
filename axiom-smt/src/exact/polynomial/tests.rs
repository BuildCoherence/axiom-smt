//! Independent tests for the sparse polynomial normal form and its exact
//! operations: a textbook reference, a seeded corpus, the algebraic laws, the
//! specification's named cases, the budget refusals and cooperative stops, and
//! a test that catches each normal-form decision.

use super::*;
use crate::check_control::{CheckControl, ResourceKind, StopReason};
use crate::query::CheckLimits;
use rug::Rational;
use std::collections::BTreeMap;

const NVARS: usize = 3;

type Ref = BTreeMap<Vec<u32>, Rational>;

/// A small variable identity for the tests.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
struct Var(u32);

fn v(n: u32) -> Var {
    Var(n)
}

/// A deterministic, seedable PRNG (splitmix64).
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

fn stopped_control() -> CheckControl {
    let control = ctrl();
    let _ = control.exhaust(ResourceKind::Memory);
    control
}

fn rat(n: i128, d: u64) -> ExactRational {
    ExactRational::from_rug(Rational::from((
        rug::Integer::from(n),
        rug::Integer::from(d),
    )))
}

fn zero_rat() -> Rational {
    Rational::from((0i64, 1u64))
}

/// A reference polynomial: a map from a 3-tuple of exponents to a rational.
fn ref_add(a: &Ref, b: &Ref) -> Ref {
    let mut out = a.clone();
    for (k, c) in b {
        let prev = out.get(k).cloned().unwrap_or_else(zero_rat);
        out.insert(k.clone(), prev + c.clone());
    }
    out.retain(|_, c| *c != zero_rat());
    out
}

fn neg_ref(b: &Ref) -> Ref {
    b.iter().map(|(k, c)| (k.clone(), -c.clone())).collect()
}

fn ref_sub(a: &Ref, b: &Ref) -> Ref {
    ref_add(a, &neg_ref(b))
}

fn ref_mul(a: &Ref, b: &Ref) -> Ref {
    let mut out = Ref::new();
    for (ka, ca) in a {
        for (kb, cb) in b {
            let k: Vec<u32> = ka.iter().zip(kb.iter()).map(|(&x, &y)| x + y).collect();
            let prev = out.get(&k).cloned().unwrap_or_else(zero_rat);
            out.insert(k, prev + ca.clone() * cb.clone());
        }
    }
    out.retain(|_, c| *c != zero_rat());
    out
}

fn ref_derivative(a: &Ref, var: usize) -> Ref {
    let mut out = Ref::new();
    for (k, c) in a {
        let exp = k[var];
        if exp == 0 {
            continue;
        }
        let mut nk = k.clone();
        nk[var] -= 1;
        let prev = out.get(&nk).cloned().unwrap_or_else(zero_rat);
        out.insert(nk, prev + c.clone() * Rational::from((exp as i64, 1u64)));
    }
    out.retain(|_, c| *c != zero_rat());
    out
}

fn ref_eval(a: &Ref, point: &[Rational]) -> Rational {
    let mut total = zero_rat();
    for (k, c) in a {
        let mut term = c.clone();
        for (i, &exp) in k.iter().enumerate() {
            for _ in 0..exp {
                term *= point[i].clone();
            }
        }
        total += term;
    }
    total
}

fn from_ref(r: &Ref) -> Polynomial<Var> {
    let terms: Vec<(ExactRational, Vec<(Var, u32)>)> = r
        .iter()
        .map(|(k, c)| {
            let mono: Vec<(Var, u32)> = k
                .iter()
                .enumerate()
                .filter(|&(_, &e)| e > 0)
                .map(|(i, &e)| (Var(i as u32), e))
                .collect();
            (ExactRational::from_rug(c.clone()), mono)
        })
        .collect();
    Polynomial::from_terms(&terms, &budget(), &ctrl()).expect("generous budget")
}

fn to_ref(p: &Polynomial<Var>) -> Ref {
    let mut m = Ref::new();
    for (c, mono) in &p.terms {
        let mut k = vec![0u32; NVARS];
        for (var, exp) in &mono.0 {
            k[var.0 as usize] = *exp;
        }
        let prev = m.get(&k).cloned().unwrap_or_else(zero_rat);
        m.insert(k, prev + c.to_rug());
    }
    m.retain(|_, c| *c != zero_rat());
    m
}

fn assert_ref_eq(r: &Ref, p: &Polynomial<Var>) {
    let pr = to_ref(p);
    let cr: Vec<(&Vec<u32>, &Rational)> = r.iter().collect();
    let pc: Vec<(&Vec<u32>, &Rational)> = pr.iter().collect();
    assert_eq!(cr.len(), pc.len(), "term counts differ");
    for i in 0..cr.len() {
        assert_eq!(cr[i].0, pc[i].0, "exponent tuples differ");
        assert_eq!(cr[i].1, pc[i].1, "coefficients differ");
    }
}

fn gen_poly(rng: &mut Rng, max_deg: u32) -> Ref {
    if rng.below(20) == 0 {
        return Ref::new();
    }
    let nterms = rng.below(5) as usize + 1;
    let mut poly = Ref::new();
    for _ in 0..nterms {
        let mut k = vec![0u32; NVARS];
        for exp in k.iter_mut() {
            if rng.below(2) == 0 && rng.below((max_deg + 1) as u64) > 0 {
                *exp = rng.below((max_deg + 1) as u64) as u32;
            }
        }
        let num = rng.below(100) as i64 - 50;
        let den = rng.below(20) + 1;
        let c = Rational::from((num, den));
        let prev = poly.get(&k).cloned().unwrap_or_else(zero_rat);
        poly.insert(k, prev + c);
    }
    poly.retain(|_, c| *c != zero_rat());
    poly
}

fn gen_big_poly(rng: &mut Rng, max_deg: u32) -> Ref {
    let nterms = rng.below(3) as usize + 1;
    let mut poly = Ref::new();
    for _ in 0..nterms {
        let mut k = vec![0u32; NVARS];
        for exp in k.iter_mut() {
            if rng.below(2) == 0 {
                *exp = rng.below((max_deg + 1) as u64) as u32;
            }
        }
        let mut n = rug::Integer::from(0i64);
        let mut d = rug::Integer::from(1i64);
        for _ in 0..34 {
            let cn = rng.below(1_000_000_000) as i64;
            let cd = rng.below(1_000_000_000) as i64 + 1;
            n = n * rug::Integer::from(1_000_000_000i64) + rug::Integer::from(cn);
            d = d * rug::Integer::from(1_000_000_000i64) + rug::Integer::from(cd);
        }
        let c = Rational::from((n, d));
        let prev = poly.get(&k).cloned().unwrap_or_else(zero_rat);
        poly.insert(k, prev + c);
    }
    poly.retain(|_, c| *c != zero_rat());
    poly
}

fn points() -> Vec<Vec<Rational>> {
    vec![
        vec![
            Rational::from((1i64, 2u64)),
            Rational::from((3i64, 1u64)),
            Rational::from((-2i64, 5u64)),
        ],
        vec![
            Rational::from((7i64, 1u64)),
            Rational::from((1i64, 1u64)),
            Rational::from((0i64, 1u64)),
        ],
        vec![
            Rational::from((0i64, 1u64)),
            Rational::from((-3i64, 1u64)),
            Rational::from((5i64, 1u64)),
        ],
    ]
}

#[test]
fn corpus_matches_reference_and_laws_hold() {
    let start = std::time::Instant::now();
    let mut rng = Rng::new(0x2F6E_2B1F_0000_0001);
    let pts = points();
    let mut pairs = 0u64;
    let mut comparisons = 0u64;
    for _ in 0..2000 {
        let ra = gen_poly(&mut rng, 4);
        let rb = gen_poly(&mut rng, 4);
        let rc = gen_poly(&mut rng, 4);
        corpus_pair(&ra, &rb, &rc, &pts, &mut comparisons);
        pairs += 1;
    }
    for _ in 0..200 {
        let ra = gen_big_poly(&mut rng, 4);
        let rb = gen_big_poly(&mut rng, 4);
        let rc = gen_big_poly(&mut rng, 4);
        corpus_pair(&ra, &rb, &rc, &pts, &mut comparisons);
        pairs += 1;
    }
    assert!(pairs >= 2000, "at least 2000 pairs");
    assert!(comparisons > 0, "reference comparisons performed");
    eprintln!(
        "corpus: {pairs} pairs, {comparisons} reference comparisons in {:?}",
        start.elapsed()
    );
}

fn corpus_pair(ra: &Ref, rb: &Ref, rc: &Ref, pts: &[Vec<Rational>], comparisons: &mut u64) {
    let a = from_ref(ra);
    let b = from_ref(rb);
    let c = from_ref(rc);
    let bgt = budget();
    let ctl = ctrl();

    let sum = a.add(&b, &bgt, &ctl).expect("add");
    assert_ref_eq(&ref_add(ra, rb), &sum);
    *comparisons += 1;
    let diff = a.subtract(&b, &bgt, &ctl).expect("subtract");
    assert_ref_eq(&ref_sub(ra, rb), &diff);
    *comparisons += 1;
    let prod = a.multiply(&b, &bgt, &ctl).expect("multiply");
    assert_ref_eq(&ref_mul(ra, rb), &prod);
    *comparisons += 1;
    for (i, _) in (0..NVARS).enumerate() {
        let d = a
            .partial_derivative(Var(i as u32), &bgt, &ctl)
            .expect("partial");
        assert_ref_eq(&ref_derivative(ra, i), &d);
        *comparisons += 1;
    }
    let sq = a.power(2, &bgt, &ctl).expect("square");
    assert_ref_eq(&ref_mul(ra, ra), &sq);
    *comparisons += 1;
    for pt in pts {
        let assign: BTreeMap<Var, ExactRational> = pt
            .iter()
            .enumerate()
            .map(|(i, r)| (Var(i as u32), ExactRational::from_rug(r.clone())))
            .collect();
        let mine = a.evaluate(&assign, &bgt, &ctl).expect("evaluate");
        assert_eq!(mine.to_rug(), ref_eval(ra, pt));
        *comparisons += 1;
    }

    // Laws, by structural equality of normal forms.
    assert_eq!(sum, b.add(&a, &bgt, &ctl).expect("add comm"));
    assert_eq!(prod, b.multiply(&a, &bgt, &ctl).expect("mul comm"));
    assert_eq!(
        sum.add(&c, &bgt, &ctl).expect("assoc add L"),
        a.add(&b.add(&c, &bgt, &ctl).expect("b+c"), &bgt, &ctl)
            .expect("assoc add R")
    );
    assert_eq!(
        prod.multiply(&c, &bgt, &ctl).expect("assoc mul L"),
        a.multiply(&b.multiply(&c, &bgt, &ctl).expect("b*c"), &bgt, &ctl)
            .expect("assoc mul R")
    );
    let dist_l = a
        .multiply(&b.add(&c, &bgt, &ctl).expect("b+c"), &bgt, &ctl)
        .expect("dist L");
    let dist_r = prod
        .add(&a.multiply(&c, &bgt, &ctl).expect("dist ac"), &bgt, &ctl)
        .expect("dist R");
    assert_eq!(dist_l, dist_r);
    assert_eq!(a.subtract(&a, &bgt, &ctl).expect("p-p"), zero());
    let z0 = zero();
    assert_eq!(a.multiply(&z0, &bgt, &ctl).expect("p*0"), z0);
    assert_eq!(a.multiply(&one(), &bgt, &ctl).expect("p*1"), a);

    // Product rule: d(a*b)/dx == a*(db/dx) + b*(da/dx).
    for i in 0..NVARS {
        let var = Var(i as u32);
        let dprod = prod.partial_derivative(var, &bgt, &ctl).expect("d prod");
        let da = a.partial_derivative(var, &bgt, &ctl).expect("da");
        let db = b.partial_derivative(var, &bgt, &ctl).expect("db");
        let rhs = a
            .multiply(&db, &bgt, &ctl)
            .expect("a*db")
            .add(&b.multiply(&da, &bgt, &ctl).expect("b*da"), &bgt, &ctl)
            .expect("product rule");
        assert_eq!(dprod, rhs, "product rule at variable {i}");
    }

    // Substituting every variable one after the other equals evaluation.
    {
        let pt = &pts[0];
        let mut sub = a.clone();
        for (i, r) in pt.iter().enumerate() {
            sub = sub
                .substitute(
                    Var(i as u32),
                    &ExactRational::from_rug(r.clone()),
                    &bgt,
                    &ctl,
                )
                .expect("substitute");
        }
        assert!(
            sub.constant_value().is_some(),
            "full substitution is constant"
        );
        let assign: BTreeMap<Var, ExactRational> = pt
            .iter()
            .enumerate()
            .map(|(i, r)| (Var(i as u32), ExactRational::from_rug(r.clone())))
            .collect();
        let ev = a.evaluate(&assign, &bgt, &ctl).expect("evaluate");
        assert_eq!(sub.constant_value().expect("constant"), ev);
    }

    // (a+b) evaluated equals the sum of the evaluations.
    for pt in pts {
        let assign: BTreeMap<Var, ExactRational> = pt
            .iter()
            .enumerate()
            .map(|(i, r)| (Var(i as u32), ExactRational::from_rug(r.clone())))
            .collect();
        let l = sum.evaluate(&assign, &bgt, &ctl).expect("eval sum");
        let r = a
            .evaluate(&assign, &bgt, &ctl)
            .expect("eval a")
            .add(&b.evaluate(&assign, &bgt, &ctl).expect("eval b"));
        assert_eq!(l, r, "sum evaluation distributes");
    }

    // Power laws.
    assert_eq!(a.power(0, &bgt, &ctl).expect("pow 0"), one());
    assert_eq!(
        zero::<Var>().power(0, &bgt, &ctl).expect("zero pow 0"),
        one()
    );
    assert_eq!(a.power(1, &bgt, &ctl).expect("pow 1"), a);
    assert_eq!(
        a.power(2, &bgt, &ctl).expect("pow 2"),
        a.multiply(&a, &bgt, &ctl).expect("a*a")
    );
}

fn univariate(x: u32, terms: &[(i128, u64, u32)]) -> Polynomial<Var> {
    let list: Vec<(ExactRational, Vec<(Var, u32)>)> = terms
        .iter()
        .map(|&(n, d, e)| (rat(n, d), vec![(v(x), e)]))
        .collect();
    Polynomial::from_terms(&list, &budget(), &ctrl()).expect("univariate")
}

fn const_poly(c: ExactRational) -> Polynomial<Var> {
    let terms: Vec<(ExactRational, Vec<(Var, u32)>)> = vec![(c, Vec::new())];
    Polynomial::from_terms(&terms, &budget(), &ctrl()).expect("const")
}

#[test]
fn named_two_x_plus_two_and_x_plus_one() {
    let p1 = Polynomial::from_terms(
        &[(rat(2, 1), vec![(v(0), 1)]), (rat(2, 1), vec![])],
        &budget(),
        &ctrl(),
    )
    .expect("2x+2");
    let p2 = Polynomial::from_terms(
        &[(rat(1, 1), vec![(v(0), 1)]), (rat(1, 1), vec![])],
        &budget(),
        &ctrl(),
    )
    .expect("x+1");
    assert_ne!(p1, p2, "2x+2 and x+1 are different");
    let f1 = p1.primitive_form(&budget(), &ctrl()).expect("primitive 1");
    let f2 = p2.primitive_form(&budget(), &ctrl()).expect("primitive 2");
    assert_eq!(f1.primitive, f2.primitive, "same primitive form");
    assert_eq!(f1.content, rat(2, 1), "content 2");
    assert_eq!(f2.content, rat(1, 1), "content 1");
}

#[test]
fn named_minus_four_x_squared_plus_six() {
    let p = Polynomial::from_terms(
        &[(rat(-4, 1), vec![(v(0), 2)]), (rat(6, 1), vec![])],
        &budget(),
        &ctrl(),
    )
    .expect("-4x^2+6");
    let f = p.primitive_form(&budget(), &ctrl()).expect("primitive");
    let expected = UnivariatePolynomial::new(vec![
        ExactInteger::from(2),
        ExactInteger::from(0),
        ExactInteger::from(-3),
    ])
    .expect("2x^2-3");
    assert_eq!(f.primitive, expected, "primitive 2x^2-3");
    assert_eq!(f.content, rat(2, 1), "content 2");
    assert_eq!(f.sign, rat(-1, 1), "sign -1");
}

#[test]
fn named_messy_terms_normalize_to_clean_spelling() {
    let clean = univariate(0, &[(3, 1, 2)]);
    // The same monomial twice.
    let twice = Polynomial::from_terms(
        &[(rat(1, 1), vec![(v(0), 2)]), (rat(2, 1), vec![(v(0), 2)])],
        &budget(),
        &ctrl(),
    )
    .expect("twice");
    // A variable repeated inside one term.
    let repeated = Polynomial::from_terms(
        &[(rat(3, 1), vec![(v(0), 1), (v(0), 1)])],
        &budget(),
        &ctrl(),
    )
    .expect("repeated");
    // A zero coefficient.
    let zero_coeff = Polynomial::from_terms(
        &[
            (rat(5, 1), vec![(v(0), 2)]),
            (rat(-2, 1), vec![(v(0), 2)]),
            (rat(0, 1), vec![(v(1), 2)]),
        ],
        &budget(),
        &ctrl(),
    )
    .expect("zero coeff");
    // A zero exponent.
    let zero_exp = Polynomial::from_terms(
        &[(rat(3, 1), vec![(v(0), 2), (v(1), 0)])],
        &budget(),
        &ctrl(),
    )
    .expect("zero exp");
    for messy in [&twice, &repeated, &zero_coeff, &zero_exp] {
        assert_eq!(*messy, clean, "messy normalizes to clean");
    }
}

#[test]
fn named_two_256_product_expands_exactly() {
    let two_256 = ExactInteger::from(2).pow(256);
    let c = ExactRational::from_integer(two_256.clone());
    let p = Polynomial::from_terms(
        &[(c.clone(), vec![(v(0), 1)]), (rat(-1, 1), vec![])],
        &budget(),
        &ctrl(),
    )
    .expect("p");
    let q = Polynomial::from_terms(
        &[(c.clone(), vec![(v(0), 1)]), (rat(-2, 1), vec![])],
        &budget(),
        &ctrl(),
    )
    .expect("q");
    let prod = p.multiply(&q, &budget(), &ctrl()).expect("product");
    let dense = prod
        .univariate_projection(&budget(), &ctrl())
        .expect("projection");
    let two_512 = two_256.clone().mul(&two_256);
    let neg_3_2_256 = ExactInteger::from(-3).mul(&two_256);
    assert_eq!(
        dense[0],
        ExactRational::from_integer(two_512),
        "x^2 coefficient"
    );
    assert_eq!(
        dense[1],
        ExactRational::from_integer(neg_3_2_256),
        "x coefficient"
    );
    assert_eq!(dense[2], rat(2, 1), "constant");
}

#[test]
fn named_i64_boundary_is_wide_not_wrapped() {
    let max = ExactInteger::from(i64::MAX);
    let min = ExactInteger::from(i64::MIN);
    let one = ExactInteger::from(1);
    let pmax = const_poly(ExactRational::from_integer(max.clone()));
    let pmin = const_poly(ExactRational::from_integer(min.clone()));
    let pone = const_poly(ExactRational::from_integer(one.clone()));
    // i64::MAX + 1 is 2^63 (wide, not wrapped to i64::MIN).
    let sum = pmax.add(&pone, &budget(), &ctrl()).expect("max+1");
    assert_eq!(
        sum.constant_value().expect("value"),
        ExactRational::from_integer(max.clone().add(&one))
    );
    assert_ne!(
        sum.constant_value().expect("value"),
        ExactRational::from_integer(ExactInteger::from(i64::MIN))
    );
    // i64::MAX * i64::MIN is the exact wide product.
    let prod = pmax.multiply(&pmin, &budget(), &ctrl()).expect("max*min");
    assert_eq!(
        prod.constant_value().expect("value"),
        ExactRational::from_integer(max.clone().mul(&min))
    );
    // i64::MAX + i64::MIN is -1 exactly.
    let s2 = pmax.add(&pmin, &budget(), &ctrl()).expect("max+min");
    assert_eq!(s2.constant_value().expect("value"), rat(-1, 1));
}

fn expect_incomplete<T: std::fmt::Debug>(
    res: Result<T, PolyError<Var>>,
    bound: Bound,
    op: Operation,
) {
    assert!(
        matches!(res, Err(PolyError::Incomplete { bound: which, operation }) if which == bound && operation == op),
        "expected Incomplete {{ {bound:?}, {op:?} }}, got {res:?}"
    );
}

fn expect_stopped<T: std::fmt::Debug>(res: Result<T, PolyError<Var>>, reason: StopReason) {
    assert!(
        matches!(res, Err(PolyError::Stopped(r)) if r == reason),
        "expected Stopped({reason:?}), got {res:?}"
    );
}

#[test]
fn budget_constructor_refuses_one_below_and_exact_succeeds() {
    let two = vec![(rat(1, 1), vec![(v(0), 1)]), (rat(1, 1), vec![(v(1), 1)])];
    expect_incomplete(
        Polynomial::from_terms(&two, &PolyBudget::new(1, 10, 1000, 100), &ctrl()),
        Bound::Monomials,
        Operation::Constructor,
    );
    Polynomial::from_terms(&two, &PolyBudget::new(2, 10, 1000, 100), &ctrl()).expect("exact");
    let big = Polynomial::from_terms(
        &[(rat(1, 1), vec![(v(0), 1), (v(1), 1)])],
        &budget(),
        &ctrl(),
    )
    .expect("x*y");
    let deg = big.total_degree();
    expect_incomplete(
        Polynomial::from_terms(
            &[(rat(1, 1), vec![(v(0), 2), (v(1), 1)])],
            &PolyBudget::new(10, deg - 1, 1000, 100),
            &ctrl(),
        ),
        Bound::Degree,
        Operation::Constructor,
    );
}

#[test]
fn budget_constructor_pins_the_term_count_at_the_work_bound() {
    // k distinct terms: the constructor admits exactly the work bound's value
    // and refuses one beyond it.
    let k = 32u64;
    let terms: Vec<(ExactRational, Vec<(Var, u32)>)> = (0..=k)
        .map(|i| (rat(1, 1), vec![(v(i as u32), 1)]))
        .collect();
    expect_incomplete(
        Polynomial::from_terms(&terms, &PolyBudget::new(u32::MAX, 1000, 1000, k), &ctrl()),
        Bound::Work,
        Operation::Constructor,
    );
    Polynomial::from_terms(
        &terms[..k as usize],
        &PolyBudget::new(u32::MAX, 1000, 1000, k),
        &ctrl(),
    )
    .expect("the work bound admits exactly its value");
    // The default budget's work bound: the constructor admits a term count far
    // beyond any finite default, so a lowered default bound is caught here.
    let wide: Vec<(ExactRational, Vec<(Var, u32)>)> = (0..100_000)
        .map(|i| (rat(1, 1), vec![(v(i as u32), 1)]))
        .collect();
    Polynomial::from_terms(&wide, &PolyBudget::generous(), &ctrl())
        .expect("the default work bound admits one hundred thousand terms");
}

#[test]
fn budget_add_refuses_one_below() {
    let a = univariate(0, &[(1, 1, 1)]);
    let b = univariate(1, &[(1, 1, 1)]);
    // a has 1 term deg 1, b has 1 term deg 1; combined 2, degree 1.
    expect_incomplete(
        a.add(&b, &PolyBudget::new(1, 10, 1000, 100), &ctrl()),
        Bound::Monomials,
        Operation::Add,
    );
    a.add(&b, &PolyBudget::new(2, 10, 1000, 100), &ctrl())
        .expect("exact");
    expect_incomplete(
        a.add(&b, &PolyBudget::new(10, 0, 1000, 100), &ctrl()),
        Bound::Degree,
        Operation::Add,
    );
    expect_incomplete(
        a.add(&b, &PolyBudget::new(10, 10, 1000, 1), &ctrl()),
        Bound::Work,
        Operation::Add,
    );
    a.add(&b, &PolyBudget::new(10, 10, 1000, 2), &ctrl())
        .expect("exact");
}

#[test]
fn budget_multiply_refuses_one_below() {
    let a = univariate(0, &[(1, 1, 1)]);
    let b = univariate(1, &[(1, 1, 1), (1, 1, 2)]);
    // a* b has 2 terms, degree 3.
    expect_incomplete(
        a.multiply(&b, &PolyBudget::new(1, 10, 1000, 100), &ctrl()),
        Bound::Monomials,
        Operation::Multiply,
    );
    a.multiply(&b, &PolyBudget::new(2, 10, 1000, 100), &ctrl())
        .expect("exact");
    expect_incomplete(
        a.multiply(&b, &PolyBudget::new(10, 2, 1000, 100), &ctrl()),
        Bound::Degree,
        Operation::Multiply,
    );
    expect_incomplete(
        a.multiply(&b, &PolyBudget::new(10, 10, 1000, 1), &ctrl()),
        Bound::Work,
        Operation::Multiply,
    );
    a.multiply(&b, &PolyBudget::new(10, 10, 1000, 2), &ctrl())
        .expect("exact");
}

#[test]
fn budget_coeff_bits_refuses_one_below() {
    let big_coeff = rat(1 << 60, 1);
    let a = Polynomial::from_terms(&[(big_coeff.clone(), vec![(v(0), 1)])], &budget(), &ctrl())
        .expect("a");
    let b = Polynomial::from_terms(&[(big_coeff.clone(), vec![(v(1), 1)])], &budget(), &ctrl())
        .expect("b");
    let cb = a.terms[0].0.significant_bits();
    // add: needed cb+1.
    expect_incomplete(
        a.add(&b, &PolyBudget::new(10, 10, cb, 100), &ctrl()),
        Bound::CoeffBits,
        Operation::Add,
    );
    a.add(&b, &PolyBudget::new(10, 10, cb + 1, 100), &ctrl())
        .expect("exact");
    // multiply: needed cb+cb+1.
    expect_incomplete(
        a.multiply(&b, &PolyBudget::new(10, 10, 2 * cb, 100), &ctrl()),
        Bound::CoeffBits,
        Operation::Multiply,
    );
    a.multiply(&b, &PolyBudget::new(10, 10, 2 * cb + 1, 100), &ctrl())
        .expect("exact");
}

#[test]
fn budget_power_degree_and_work() {
    let a = univariate(0, &[(1, 1, 1)]);
    expect_incomplete(
        a.power(10, &PolyBudget::new(100, 9, 1000, 1000), &ctrl()),
        Bound::Degree,
        Operation::Power,
    );
    a.power(10, &PolyBudget::new(100, 10, 1000, 1000), &ctrl())
        .expect("exact degree");
    // a has 1 term; a^10 has 1 term, degree 10, work 1.
    expect_incomplete(
        a.power(10, &PolyBudget::new(100, 10, 1000, 0), &ctrl()),
        Bound::Work,
        Operation::Power,
    );
}

#[test]
fn huge_powers_are_refused_by_their_budget_bounds() {
    let a = Polynomial::from_terms(
        &[(rat(1, 1), vec![(v(0), 1)]), (rat(1, 1), vec![])],
        &budget(),
        &ctrl(),
    )
    .expect("x+1");
    let res = a.power(u32::MAX, &PolyBudget::new(1024, 100, 10000, 10000), &ctrl());
    expect_incomplete(res, Bound::Degree, Operation::Power);

    // A constant with a ~300-digit numerator raised to 1_000_000.
    let mut rng = Rng::new(7);
    let mut n = rug::Integer::from(1i64);
    for _ in 0..34 {
        n = n * rug::Integer::from(1_000_000_000i64)
            + rug::Integer::from(rng.below(1_000_000_000) as i64);
    }
    let big_const = Polynomial::from_terms(
        &[(
            ExactRational::from_rug(Rational::from((n.clone(), rug::Integer::from(1i64)))),
            vec![],
        )],
        &budget(),
        &ctrl(),
    )
    .expect("const");
    let cb = big_const.terms[0].0.significant_bits();
    let res = big_const.power(1_000_000, &PolyBudget::new(1024, 100, cb, 10000), &ctrl());
    expect_incomplete(res, Bound::CoeffBits, Operation::Power);
}

#[test]
fn exponent_sum_overflow_is_incomplete_not_wrapped() {
    let term = vec![(rat(1, 1), vec![(v(0), u32::MAX), (v(0), u32::MAX)])];
    let res = Polynomial::from_terms(&term, &PolyBudget::new(10, 10, 1000, 100), &ctrl());
    expect_incomplete(res, Bound::Degree, Operation::Constructor);
}

#[test]
fn stopped_control_refuses_every_budgeted_operation() {
    let reason = StopReason::ResourceExhausted(ResourceKind::Memory);
    let ctl = stopped_control();
    let a = univariate(0, &[(1, 1, 1)]);
    let b = univariate(1, &[(1, 1, 1)]);
    let terms = vec![(rat(1, 1), vec![(v(0), 1)])];
    expect_stopped(Polynomial::from_terms(&terms, &budget(), &ctl), reason);
    expect_stopped(a.add(&b, &budget(), &ctl), reason);
    expect_stopped(a.subtract(&b, &budget(), &ctl), reason);
    expect_stopped(a.multiply(&b, &budget(), &ctl), reason);
    expect_stopped(a.power(2, &budget(), &ctl), reason);
    expect_stopped(a.scale(&rat(2, 1), &budget(), &ctl), reason);
    expect_stopped(a.partial_derivative(v(0), &budget(), &ctl), reason);
    expect_stopped(a.substitute(v(0), &rat(2, 1), &budget(), &ctl), reason);
    let assign: BTreeMap<Var, ExactRational> =
        BTreeMap::from([(v(0), rat(2, 1)), (v(1), rat(3, 1))]);
    expect_stopped(a.evaluate(&assign, &budget(), &ctl), reason);
    expect_stopped(a.univariate_projection(&budget(), &ctl), reason);
    expect_stopped(a.primitive_form(&budget(), &ctl), reason);
}

#[test]
fn operands_unchanged_after_refusal() {
    let a = univariate(0, &[(1, 1, 2)]);
    let b = univariate(1, &[(1, 1, 2)]);
    let a_saved = a.clone();
    let b_saved = b.clone();
    let _ = a.multiply(&b, &PolyBudget::new(0, 0, 0, 0), &ctrl());
    assert_eq!(a, a_saved, "self unchanged after refusal");
    assert_eq!(b, b_saved, "other unchanged after refusal");
    let ctl = stopped_control();
    let _ = a.add(&b, &budget(), &ctl);
    assert_eq!(a, a_saved);
    assert_eq!(b, b_saved);
}

#[test]
fn projection_and_derivation_budgets() {
    let a = univariate(0, &[(1, 1, 3)]); // x^3
    expect_incomplete(
        a.univariate_projection(&PolyBudget::new(10, 2, 1000, 100), &ctrl()),
        Bound::Degree,
        Operation::Projection,
    );
    a.univariate_projection(&PolyBudget::new(10, 3, 1000, 100), &ctrl())
        .expect("exact");
    expect_incomplete(
        a.univariate_projection(&PolyBudget::new(0, 3, 1000, 100), &ctrl()),
        Bound::Monomials,
        Operation::Projection,
    );
    let d = a.partial_derivative(v(0), &budget(), &ctrl()).expect("d");
    assert_eq!(d, univariate(0, &[(3, 1, 2)]), "d(x^3) = 3x^2");
}

// Each test below pins one normal-form decision: it passes on the correct
// implementation and fails when that decision is broken.

#[test]
fn decision_equal_monomials_are_combined() {
    let p = Polynomial::from_terms(
        &[(rat(1, 1), vec![(v(0), 1)]), (rat(2, 1), vec![(v(0), 1)])],
        &budget(),
        &ctrl(),
    )
    .expect("x + 2x");
    assert_eq!(
        p,
        univariate(0, &[(3, 1, 1)]),
        "equal monomials combine to 3x"
    );
    assert_eq!(p.terms.len(), 1, "one term, not two");
}

#[test]
fn decision_zero_coefficient_is_dropped() {
    let p = Polynomial::from_terms(
        &[(rat(1, 1), vec![(v(0), 1)]), (rat(-1, 1), vec![(v(0), 1)])],
        &budget(),
        &ctrl(),
    )
    .expect("x - x");
    assert!(p.is_zero(), "cancelling terms leave zero");
    assert!(p.terms.is_empty(), "zero is the empty list");
}

#[test]
fn decision_monomial_order_is_graded_highest_first() {
    let p = Polynomial::from_terms(
        &[(rat(1, 1), vec![(v(0), 1)]), (rat(1, 1), vec![(v(0), 2)])],
        &budget(),
        &ctrl(),
    )
    .expect("x + x^2");
    assert_eq!(
        p.terms[0].1,
        Monomial(vec![(v(0), 2)]),
        "x^2 first (highest degree)"
    );
}

#[test]
fn decision_subtract_keeps_the_sign() {
    let p = univariate(0, &[(1, 1, 1)]);
    let diff = p.subtract(&p, &budget(), &ctrl()).expect("x - x");
    assert!(diff.is_zero(), "x - x is zero");
    let q = univariate(0, &[(5, 1, 1)]);
    let d = p.subtract(&q, &budget(), &ctrl()).expect("x - 5x");
    assert_eq!(d, univariate(0, &[(-4, 1, 1)]), "x - 5x = -4x");
}

#[test]
fn decision_derivative_multiplies_by_exponent() {
    let p = univariate(0, &[(1, 1, 2)]);
    let d = p
        .partial_derivative(v(0), &budget(), &ctrl())
        .expect("d/dx x^2");
    assert_eq!(d, univariate(0, &[(2, 1, 1)]), "d/dx x^2 = 2x");
}

#[test]
fn decision_derivative_of_constant_is_zero() {
    let p = univariate(0, &[(5, 1, 0)]);
    let d = p
        .partial_derivative(v(0), &budget(), &ctrl())
        .expect("d/dx 5");
    assert!(d.is_zero(), "d/dx of a constant is zero");
}

#[test]
fn decision_missing_variable_is_refused() {
    let p = univariate(0, &[(1, 1, 1)]);
    let assign: BTreeMap<Var, ExactRational> = BTreeMap::new();
    let res = p.evaluate(&assign, &budget(), &ctrl());
    assert!(
        matches!(res, Err(PolyError::MissingVariable(var)) if var == v(0)),
        "missing variable refused"
    );
}

#[test]
fn decision_projection_refuses_two_variables() {
    let p = Polynomial::from_terms(
        &[(rat(1, 1), vec![(v(0), 1), (v(1), 1)])],
        &budget(),
        &ctrl(),
    )
    .expect("x*y");
    let res = p.univariate_projection(&budget(), &ctrl());
    assert!(
        matches!(res, Err(PolyError::UnresolvedVariables(vars)) if vars.len() == 2),
        "two variables are refused"
    );
}

#[test]
fn decision_content_sign_is_recorded() {
    let p = Polynomial::from_terms(
        &[(rat(-4, 1), vec![(v(0), 2)]), (rat(6, 1), vec![])],
        &budget(),
        &ctrl(),
    )
    .expect("-4x^2+6");
    let f = p.primitive_form(&budget(), &ctrl()).expect("form");
    assert_eq!(f.sign, rat(-1, 1), "sign recorded as -1");
}

#[test]
fn decision_primitive_is_divided_by_content() {
    let p = Polynomial::from_terms(
        &[(rat(2, 1), vec![(v(0), 1)]), (rat(2, 1), vec![])],
        &budget(),
        &ctrl(),
    )
    .expect("2x+2");
    let f = p.primitive_form(&budget(), &ctrl()).expect("form");
    assert_eq!(f.content, rat(2, 1), "content 2 removed");
    let expected =
        UnivariatePolynomial::new(vec![ExactInteger::from(1), ExactInteger::from(1)]).expect("x+1");
    assert_eq!(f.primitive, expected, "primitive x+1 (divided by 2)");
    // content * sign * primitive reproduces the original exactly.
    let mut rebuilt_terms: Vec<(ExactRational, Vec<(Var, u32)>)> = Vec::new();
    for i in 0..=f.primitive.degree() {
        let ci = f.primitive.coefficient(i);
        let coeff = f
            .content
            .clone()
            .mul(&f.sign)
            .mul(&ExactRational::from_integer(ci.clone()));
        if coeff.numerator().is_zero() {
            continue;
        }
        let mono: Vec<(Var, u32)> = if i == 0 {
            Vec::new()
        } else {
            vec![(v(0), i as u32)]
        };
        rebuilt_terms.push((coeff, mono));
    }
    let rebuilt = Polynomial::from_terms(&rebuilt_terms, &budget(), &ctrl()).expect("back");
    assert_eq!(rebuilt, p, "back-multiplication recovers the original");
}

#[test]
fn decision_multiply_bound_checked_before() {
    let a = univariate(0, &[(1, 1, 1)]);
    let b = univariate(1, &[(1, 1, 1), (1, 1, 2)]);
    let res = a.multiply(&b, &PolyBudget::new(1, 10, 1000, 100), &ctrl());
    expect_incomplete(res, Bound::Monomials, Operation::Multiply);
}

#[test]
fn decision_exponent_addition_is_checked() {
    let term = vec![(
        rat(1, 1),
        vec![(v(0), u32::MAX / 2 + 1), (v(0), u32::MAX / 2 + 1)],
    )];
    let res = Polynomial::from_terms(&term, &PolyBudget::new(10, 10, 1000, 100), &ctrl());
    expect_incomplete(res, Bound::Degree, Operation::Constructor);
}

#[test]
fn decision_control_is_polled() {
    let reason = StopReason::ResourceExhausted(ResourceKind::Memory);
    let ctl = stopped_control();
    let a = univariate(0, &[(1, 1, 1)]);
    let b = univariate(1, &[(1, 1, 1)]);
    expect_stopped(a.multiply(&b, &budget(), &ctl), reason);
    expect_stopped(a.add(&b, &budget(), &ctl), reason);
}
