//! The uncertified route: the same forms decided without a certifier, the
//! build's route chosen by the `certify` feature, and a planted missed
//! conflict rejected by the exact evaluation of the originals.

use std::io::Cursor;
use std::rc::Rc;

use crate::check_control::CheckControl;
use crate::elaboration::real_syntax::lowering::pipe::{read, run};
use crate::elaboration::real_syntax::lowering::Breakage;
use crate::elaboration::real_syntax::RealSyntaxSort;
use crate::engine::theory::lra::join::{check_lowered_default_planted, Decision, Declared, Plant};
use crate::query::CheckLimits;

use super::join_plants::{KNOWN, PRELUDE};
use super::{decide, decide_on, Route, NODE_BUDGET};

fn control() -> Rc<CheckControl> {
    Rc::new(CheckControl::new(&CheckLimits::default()))
}

fn script(body: &str) -> String {
    format!("{PRELUDE}{body}(check-sat)")
}

/// The uncertified route answers every form as both reference solvers do:
/// a model only after the exact evaluation, a refutation uncertified.
#[test]
fn every_form_gets_its_uncertified_answer() {
    for &(body, sat) in KNOWN {
        let decision = decide_on(
            &mut Cursor::new(script(body).as_bytes()),
            control(),
            usize::MAX,
            Route::Uncertified,
        );
        let expected = if sat {
            matches!(decision, Decision::CheckedSat)
        } else {
            matches!(decision, Decision::UncertifiedUnsat)
        };
        assert!(expected, "{body}: expected sat {sat}, got {decision:?}");
    }
}

/// The build's route: certified with the `certify` feature, uncertified
/// without it.
#[test]
fn the_build_route_follows_the_certify_feature() {
    let decision = decide(
        &mut Cursor::new(script("(assert (> x 1))(assert (< x 0))").as_bytes()),
        control(),
        usize::MAX,
    );
    #[cfg(feature = "certify")]
    assert!(matches!(decision, Decision::CheckedUnsat), "{decision:?}");
    #[cfg(not(feature = "certify"))]
    assert!(
        matches!(decision, Decision::UncertifiedUnsat),
        "{decision:?}"
    );
}

/// The uncertified route with one planted defect, on a script's lowering.
fn planted(body: &str, plant: Plant) -> Decision {
    let control = control();
    let parsed = read(&mut Cursor::new(script(body).as_bytes()), &control).unwrap();
    let (context, arena, lowered, frozen) =
        run(&parsed, &control, NODE_BUDGET, Breakage::Faithful).unwrap();
    let declared: Vec<Declared> = lowered
        .variables
        .iter()
        .map(|variable| Declared {
            name: variable.name.clone(),
            node: variable.node,
            real: variable.sort == RealSyntaxSort::Real,
        })
        .collect();
    check_lowered_default_planted(
        context.bool_sort(),
        arena,
        &lowered.roots,
        &declared,
        &frozen,
        control,
        usize::MAX,
        plant,
    )
    .unwrap()
}

/// A missed conflict: either atom of an infeasible pair, unbound from the
/// theory, leaves the search a model of the other alone. The evaluation of
/// the originals rejects that model; the route never answers sat on it.
#[test]
fn a_missed_conflict_is_rejected_by_the_evaluation() {
    let body = "(assert (> x 1))(assert (< x 0))";
    assert!(matches!(
        planted(body, Plant::Faithful),
        Decision::UncertifiedUnsat
    ));
    for position in 0..2 {
        let decision = planted(body, Plant::UnboundAtom(position));
        assert!(
            matches!(&decision, Decision::Rejected(_)),
            "atom {position}: {decision:?}"
        );
    }
}
