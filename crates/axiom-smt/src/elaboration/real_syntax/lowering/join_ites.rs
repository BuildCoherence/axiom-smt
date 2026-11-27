//! Real `ite`s the certifier reads as opaque columns, through the reader,
//! the lowering and the join to a checked decision.

use std::io::Cursor;
use std::rc::Rc;

use crate::check_control::CheckControl;
use crate::elaboration::real_syntax::lowering::pipe::{read, run};
use crate::elaboration::real_syntax::lowering::Breakage;
use crate::elaboration::real_syntax::RealSyntaxSort;
use crate::engine::hash::FxHashMap;
#[cfg(feature = "certify")]
use crate::engine::theory::lra::join::{check_lowered_columns_reversed, Declared};
use crate::engine::theory::lra::join::{join, Decision};
use crate::query::CheckLimits;

use super::decide;

const PRELUDE: &str = "(set-logic QF_LRA)(declare-const x Real)(declare-const y Real)\
    (declare-const z Real)(declare-const p Bool)(declare-const q Bool)";

/// One script per shape, with the answer both reference solvers give it.
const ITES: &[(&str, bool)] = &[
    // The column takes the branch the condition selects.
    (
        "(assert (< (ite p x y) 0))(assert (> x 0))(assert (< y 0))",
        true,
    ),
    (
        "(assert (> (ite p x y) 0))(assert (< x 0))(assert (< y 0))",
        false,
    ),
    // A condition over the reals.
    ("(assert (= z (ite (> x 1) x (- x))))(assert (< z 0))", true),
    (
        "(assert (= z (ite (> x 1) x (- x))))(assert (< z (- 1)))",
        false,
    ),
    // An ite in another ite's branch.
    (
        "(assert (= z (ite p (ite q x y) 5)))(assert (> z 6))(assert (< x 0))(assert (< y 0))",
        false,
    ),
    (
        "(assert (= z (ite p (ite q x y) 5)))(assert (> z 6))(assert (< x 0))(assert (> y 7))",
        true,
    ),
    // One ite under two atoms.
    (
        "(assert (> (ite p x y) 1))(assert (< (ite p x y) 2))(assert (= x 0))",
        true,
    ),
    (
        "(assert (> (ite p x y) 1))(assert (< (ite p x y) 2))(assert (= x 0))(assert (= y 3))",
        false,
    ),
    // An ite inside the condition's comparison.
    (
        "(assert (> (ite (< (ite p x y) 0) x y) 3))(assert (< x 3))(assert (< y 3))",
        false,
    ),
    (
        "(assert (> (ite (< (ite p x y) 0) x y) 3))(assert (< x 3))(assert (> y 4))",
        true,
    ),
];

fn decision(body: &str) -> Decision {
    let script = format!("{PRELUDE}{body}(check-sat)");
    let control = Rc::new(CheckControl::new(&CheckLimits::default()));
    decide(&mut Cursor::new(script.as_bytes()), control, usize::MAX)
}

/// Every shape decides as both reference solvers do; a SAT answer is the
/// evaluator's on the originals with the ite as written, so the model it
/// judges names no ite column.
#[cfg(feature = "certify")]
#[test]
fn real_ite_columns_decide_as_both_solvers_do() {
    for &(body, sat) in ITES {
        let decision = decision(body);
        assert!(
            if sat {
                matches!(decision, Decision::CheckedSat)
            } else {
                matches!(decision, Decision::CheckedUnsat)
            },
            "{body}: {decision:?}"
        );
    }
}

fn lowered_join(body: &str) -> usize {
    let script = format!("{PRELUDE}{body}(check-sat)");
    let control = Rc::new(CheckControl::new(&CheckLimits::default()));
    let parsed = read(&mut Cursor::new(script.as_bytes()), &control).unwrap();
    let (_, mut arena, lowered, frozen) =
        run(&parsed, &control, 1_000, Breakage::Faithful).unwrap();
    let indices: FxHashMap<_, _> = lowered
        .variables
        .iter()
        .filter(|variable| variable.sort == RealSyntaxSort::Real)
        .map(|variable| variable.node)
        .zip(0..)
        .collect();
    let joined = join(&mut arena, &lowered.roots, &indices, &frozen, &control)
        .unwrap()
        .unwrap();
    assert_eq!(joined.graph.definitions.len(), 4 * joined.ites.len());
    joined.ites.len()
}

/// One column per ite node: shared under two atoms it is one column, nested
/// it is two, folded (a literal condition or equal branches) it is none.
#[test]
fn an_ite_node_is_one_column_however_often_it_is_used() {
    assert_eq!(
        lowered_join("(assert (> (ite p x y) 1))(assert (< (ite p x y) 2))"),
        1
    );
    assert_eq!(lowered_join("(assert (> (ite p (ite q x y) 5) 1))"), 2);
    assert_eq!(
        lowered_join("(assert (> (ite true x y) 1))(assert (> (ite p x x) 1))"),
        0
    );
}

/// Columns in an order the certifier does not number them in are refused,
/// never an answer.
#[cfg(feature = "certify")]
#[test]
fn ite_columns_out_of_node_order_are_refused() {
    let script =
        format!("{PRELUDE}(assert (> (ite p x y) 1))(assert (< (ite q y z) 0))(check-sat)");
    let control = Rc::new(CheckControl::new(&CheckLimits::default()));
    let parsed = read(&mut Cursor::new(script.as_bytes()), &control).unwrap();
    let (context, arena, lowered, frozen) =
        run(&parsed, &control, 1_000, Breakage::Faithful).unwrap();
    let declared: Vec<_> = lowered
        .variables
        .iter()
        .map(|variable| Declared {
            name: variable.name.clone(),
            node: variable.node,
            real: variable.sort == RealSyntaxSort::Real,
        })
        .collect();
    let decision = check_lowered_columns_reversed(
        context.bool_sort(),
        arena,
        &lowered.roots,
        &declared,
        &frozen,
        control,
        usize::MAX,
    )
    .unwrap();
    assert!(
        matches!(&decision, Decision::Refused(reason) if reason.contains("VariableCensus")),
        "{decision:?}"
    );
}
