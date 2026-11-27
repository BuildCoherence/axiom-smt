//! Budget refusals and cooperative stops for the resultant and discriminant: each
//! bound exhausted independently, nothing partial, the adequate budget succeeds,
//! and the already-stopped control gives the stop.

use crate::check_control::{CheckControl, ResourceKind};
use crate::engine::num::resultants::{discriminant, resultant};
use crate::exact::polynomial::{Bound, Operation, PolyBudget, PolyError, Polynomial};
use crate::exact::ExactRational;
use crate::query::CheckLimits;

#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
struct Vv(u32);

fn vv(n: u32) -> Vv {
    Vv(n)
}

fn budget() -> PolyBudget {
    PolyBudget::generous()
}

fn ctrl() -> CheckControl {
    CheckControl::new(&CheckLimits::default())
}

fn irat(n: i128) -> ExactRational {
    ExactRational::from_rug(rug::Rational::from((
        rug::Integer::from(n),
        rug::Integer::from(1u64),
    )))
}

fn ipoly(terms: &[(i128, Vec<(Vv, u32)>)]) -> Polynomial<Vv> {
    let (b, c) = (budget(), ctrl());
    let raw: Vec<(ExactRational, Vec<(Vv, u32)>)> = terms
        .iter()
        .map(|&(n, ref e)| (irat(n), e.clone()))
        .collect();
    Polynomial::from_terms(&raw, &b, &c).expect("polynomial construction")
}

fn stopped_control() -> CheckControl {
    let control = ctrl();
    let _ = control.exhaust(ResourceKind::Memory);
    control
}

fn assert_incomplete(result: Result<Polynomial<Vv>, PolyError<Vv>>, bound: Bound, op: Operation) {
    match result {
        Err(PolyError::Incomplete {
            bound: b,
            operation: o,
        }) => {
            assert_eq!(b, bound, "bound");
            assert_eq!(o, op, "operation");
        }
        other => panic!("expected Incomplete, got {:?}", other),
    }
}

fn sample() -> Polynomial<Vv> {
    ipoly(&[(1, vec![(vv(0), 2)]), (1, vec![(vv(1), 1)]), (2, vec![])])
}

#[test]
fn resultant_names_each_exhausted_bound() {
    let f = sample();
    let g = ipoly(&[(1, vec![(vv(0), 1)]), (3, vec![])]);
    let x = vv(0);
    assert_incomplete(
        resultant(
            &f,
            &g,
            x,
            &PolyBudget::new(u32::MAX, 1, u64::MAX, u64::MAX),
            &ctrl(),
        ),
        Bound::Degree,
        Operation::Resultant,
    );
    assert_incomplete(
        resultant(
            &f,
            &g,
            x,
            &PolyBudget::new(u32::MAX, u32::MAX, u64::MAX, 0),
            &ctrl(),
        ),
        Bound::Work,
        Operation::Resultant,
    );
    assert_incomplete(
        resultant(
            &f,
            &g,
            x,
            &PolyBudget::new(0, u32::MAX, u64::MAX, u64::MAX),
            &ctrl(),
        ),
        Bound::Monomials,
        Operation::Resultant,
    );
    assert_incomplete(
        resultant(
            &f,
            &g,
            x,
            &PolyBudget::new(u32::MAX, u32::MAX, 0, u64::MAX),
            &ctrl(),
        ),
        Bound::CoeffBits,
        Operation::Resultant,
    );
    let ok = resultant(&f, &g, x, &budget(), &ctrl()).expect("adequate budget");
    assert!(!ok.is_zero());
}

#[test]
fn discriminant_names_each_exhausted_bound() {
    let f = sample();
    let x = vv(0);
    assert_incomplete(
        discriminant(
            &f,
            x,
            &PolyBudget::new(u32::MAX, 1, u64::MAX, u64::MAX),
            &ctrl(),
        ),
        Bound::Degree,
        Operation::Discriminant,
    );
    assert_incomplete(
        discriminant(
            &f,
            x,
            &PolyBudget::new(u32::MAX, u32::MAX, u64::MAX, 0),
            &ctrl(),
        ),
        Bound::Work,
        Operation::Discriminant,
    );
    assert_incomplete(
        discriminant(
            &f,
            x,
            &PolyBudget::new(0, u32::MAX, u64::MAX, u64::MAX),
            &ctrl(),
        ),
        Bound::Monomials,
        Operation::Discriminant,
    );
    assert_incomplete(
        discriminant(
            &f,
            x,
            &PolyBudget::new(u32::MAX, u32::MAX, 0, u64::MAX),
            &ctrl(),
        ),
        Bound::CoeffBits,
        Operation::Discriminant,
    );
    let ok = discriminant(&f, x, &budget(), &ctrl()).expect("adequate budget");
    assert!(!ok.is_zero());
}

#[test]
fn an_already_stopped_control_gives_the_stop() {
    let f = sample();
    let g = sample();
    let x = vv(0);
    let control = stopped_control();
    match resultant(&f, &g, x, &budget(), &control) {
        Err(PolyError::Stopped(_)) => {}
        other => panic!("expected Stopped, got {:?}", other),
    }
    match discriminant(&f, x, &budget(), &control) {
        Err(PolyError::Stopped(_)) => {}
        other => panic!("expected Stopped, got {:?}", other),
    }
}

#[test]
fn heavy_resultant_stays_in_the_work_budget() {
    // Two degree-4 polynomials in three variables with roughly-300-digit
    // coefficients. The budget counts work in term units: the resultant
    // charges f.term_count() + g.term_count() against max_work before it runs
    // the subresultant sequence.
    fn big(seed: u64) -> ExactRational {
        let mut r = rug::Integer::from(0u64);
        let mut s = seed;
        for _ in 0..16 {
            s = s.wrapping_add(0x9E37_79B9_7F4A_7C15);
            let mut z = s;
            z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
            z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
            z ^= z >> 31;
            r *= rug::Integer::from(u64::MAX) + 1;
            r += rug::Integer::from(z);
        }
        ExactRational::from_rug(rug::Rational::from((r, rug::Integer::from(1u64))))
    }
    let x = vv(0);
    let y = vv(1);
    let z = vv(2);
    let monos: Vec<Vec<(Vv, u32)>> = vec![
        vec![(x, 4), (y, 4)],
        vec![(x, 4), (z, 3)],
        vec![(x, 3), (y, 2)],
        vec![(x, 2), (y, 1), (z, 1)],
        vec![(x, 1), (y, 1), (z, 1)],
        vec![],
    ];
    let (b, c) = (budget(), ctrl());
    let fterms: Vec<(ExactRational, Vec<(Vv, u32)>)> = monos
        .iter()
        .enumerate()
        .map(|(i, m)| (big(101 + i as u64), m.clone()))
        .collect();
    let f = Polynomial::from_terms(&fterms, &b, &c).expect("f");
    let gterms: Vec<(ExactRational, Vec<(Vv, u32)>)> = monos
        .iter()
        .enumerate()
        .map(|(i, m)| (big(202 + i as u64), m.clone()))
        .collect();
    let g = Polynomial::from_terms(&gterms, &b, &c).expect("g");
    let work_units = f.term_count() as u64 + g.term_count() as u64;
    assert!(work_units > 1, "the heavy input charges work units");
    // One work unit short of the charge, the budget refuses before the
    // sequence runs: the refusal names the Work bound and the Resultant
    // operation, and no sequence step was taken.
    assert_incomplete(
        resultant(
            &f,
            &g,
            x,
            &PolyBudget::new(u32::MAX, u32::MAX, u64::MAX, work_units - 1),
            &ctrl(),
        ),
        Bound::Work,
        Operation::Resultant,
    );
    // The generous budget charges at most its stated bound: the heavy
    // resultant finishes under it, and the result is nonzero.
    let r = resultant(&f, &g, x, &budget(), &ctrl()).expect("generous budget");
    assert!(!r.is_zero());
}
