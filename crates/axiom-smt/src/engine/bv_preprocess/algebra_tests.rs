use super::super::checked_roots::View;
use crate::certify::bv_algebra::*;
use crate::check_control::CheckControl;
use crate::command::execute;
use crate::engine::bv_query;
use crate::engine::hash::FxHashSet;
use crate::engine::ir::{AtomKind, BvKind, BvProblem, IrId, IrKind};
use crate::query::CheckLimits;
use crate::reader::{ReadOutcome, SExprReader};
use crate::session::{CheckStatus, Session};
use crate::term::Operator;

const LIMIT: usize = 100_000;

fn control() -> CheckControl {
    CheckControl::new(&CheckLimits::default())
}

fn execute_text(session: &mut Session, text: &str) {
    let mut reader = SExprReader::new("algebra.smt2");
    reader.feed(text.as_bytes()).unwrap();
    reader.finish();
    while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
        execute(session, form, CheckLimits::default()).unwrap();
    }
}

fn session(formula: &str, width: u32) -> Session {
    let mut session = Session::try_with_config(crate::query::SessionConfig {
        logic: crate::query::Logic::QfBv,
        proof_mode: crate::query::ProofMode::Disabled,
    })
    .unwrap();
    execute_text(
        &mut session,
        &format!(
            "(declare-const a (_ BitVec {width})) (declare-const b (_ BitVec {width}))
        (declare-const c (_ BitVec {width})) (assert {formula})"
        ),
    );
    session
}

fn problem(formula: &str, width: u32) -> BvProblem {
    let mut session = session(formula, width);
    let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
    bv_query::lower(&snapshot, &control()).unwrap().problem
}

fn group(source: &BvProblem, id: IrId) -> Group<IrId> {
    Group {
        epoch: source.epoch(),
        roots: source
            .roots()
            .iter()
            .map(|root| crate::certify::bv_roots::Root {
                ordinal: root.ordinal,
                node: root.node,
            })
            .collect(),
        equalities: vec![id],
    }
}

fn equality(source: &BvProblem) -> IrId {
    source
        .nodes()
        .iter()
        .find(|node| node.kind == IrKind::Ground(Operator::Equal))
        .unwrap()
        .id
}

fn target(source: &BvProblem, ids: &[IrId]) -> BvProblem {
    let selected: FxHashSet<_> = ids.iter().copied().collect();
    source
        .with_true_equalities(&selected, &control(), &mut |_| Ok(()))
        .unwrap()
}

fn accepted(source: &BvProblem, group: &Group<IrId>, target: BvProblem) -> bool {
    check(
        View(source),
        View(&target),
        group,
        &mut Work::new(&control(), LIMIT),
    )
    .is_ok()
}

fn refuse(formula: &str, width: u32) {
    let source = problem(formula, width);
    let id = equality(&source);
    assert!(
        !accepted(&source, &group(&source, id), target(&source, &[id])),
        "{formula}"
    );
}

const PRODUCTS: [&str; 7] = [
    "(= (bvshl (bvmul a b) (bvlshr a b)) (bvmul a (bvshl b (bvlshr a b))))",
    "(= (bvshl (bvmul a (bvnot b)) b) (bvmul a (bvshl (bvnot b) b)))",
    "(= (bvshl (bvmul a (bvor a b)) b) (bvmul a (bvshl (bvor a b) b)))",
    "(= (bvshl (bvmul a (bvshl a b)) b) (bvmul a (bvshl (bvshl a b) b)))",
    "(= (bvshl (bvmul b (bvor a b)) a) (bvmul (bvor a b) (bvshl b a)))",
    "(= (bvadd a (bvmul (bvneg b) b)) (bvadd a (bvneg (bvmul b b))))",
    "(= (bvmul a (bvmul (bvneg b) b)) (bvneg (bvmul a (bvmul b b))))",
];

#[test]
fn seven_product_identities_reach_the_public_checked_terminal() {
    for formula in PRODUCTS {
        let source = problem(formula, 4);
        let id = equality(&source);
        assert!(accepted(
            &source,
            &group(&source, id),
            target(&source, &[id])
        ));
        let original = problem(&format!("(not {formula})"), 4);
        let id = equality(&original);
        super::super::with_checked_roots(&original, &control(), LIMIT, |input| {
            assert_eq!(input.nodes().len(), original.nodes().len());
            assert_eq!(input.roots(), original.roots());
            assert_eq!(
                input
                    .nodes()
                    .iter()
                    .find(|node| node.id == id)
                    .unwrap()
                    .kind,
                IrKind::Ground(Operator::BoolConst(true))
            );
            Ok(())
        })
        .unwrap();
        let mut session = session(&format!("(not {formula})"), 32);
        assert_eq!(
            session.check(&[], CheckLimits::default()).unwrap(),
            CheckStatus::Unsat
        );
    }
}

#[test]
fn commutative_bitwise_factors_reach_the_public_checked_terminal() {
    for operator in ["bvand", "bvor", "bvxor"] {
        for width in [1, 4, 32, 65] {
            for (left, right) in [
                (format!("({operator} a b)"), format!("({operator} b a)")),
                (
                    format!("({operator} a ({operator} b c))"),
                    format!("({operator} ({operator} c b) a)"),
                ),
                (format!("({operator} a b c)"), format!("({operator} b a c)")),
            ] {
                let formula = format!("(= (bvmul c (bvshl {left} b)) (bvshl (bvmul c {right}) b))");
                let source = problem(&formula, width);
                let id = equality(&source);
                assert!(accepted(
                    &source,
                    &group(&source, id),
                    target(&source, &[id])
                ));
                let mut session = session(&format!("(not {formula})"), width);
                assert_eq!(
                    session.check(&[], CheckLimits::default()).unwrap(),
                    CheckStatus::Unsat,
                    "{operator}, width={width}"
                );
            }
        }
    }
}

#[test]
fn commutative_factors_preserve_operator_and_multiplicity() {
    for formula in [
        "(= (bvmul c (bvor a b)) (bvmul c (bvand b a)))",
        "(= (bvmul c (bvxor a b)) (bvmul c (bvor b a)))",
        "(= (bvmul c (bvxor a a b)) (bvmul c (bvxor b b a)))",
        "(= (bvshl c (bvor a b)) (bvshl c (bvand b a)))",
    ] {
        refuse(formula, 4);
        let mut session = session(&format!("(not {formula})"), 4);
        assert_eq!(
            session.check(&[], CheckLimits::default()).unwrap(),
            CheckStatus::Sat
        );
    }
}

#[test]
fn symbolic_and_overshift_factors_and_width_one_coefficients_are_valid() {
    for (formula, width) in [
        ("(= (bvshl (bvmul a b) #xf) (bvmul a (bvshl b #xf)))", 4),
        ("(= (bvneg (bvmul a b)) (bvmul (bvneg a) b))", 1),
        ("(= (bvneg a) a)", 1),
        ("(= (bvneg (bvmul (bvneg a) b)) (bvmul a b))", 4),
    ] {
        let source = problem(formula, width);
        let id = equality(&source);
        assert!(accepted(
            &source,
            &group(&source, id),
            target(&source, &[id])
        ));
    }
}

pub(in crate::engine::bv_preprocess) fn check_nonidentities() {
    for formula in [
        "(= (bvshl (bvshl a #x8) #x8) (bvshl a (bvadd #x8 #x8)))",
        "(= (bvshl a #x5) (bvshl a #x1))",
        "(= (bvlshr (bvmul a b) #x1) (bvmul a (bvlshr b #x1)))",
        "(= ((_ sign_extend 4) (bvneg a)) (bvneg ((_ sign_extend 4) a)))",
        "(= ((_ zero_extend 4) (bvmul a b)) (bvmul ((_ zero_extend 4) a) ((_ zero_extend 4) b)))",
        "(= ((_ extract 3 2) (bvmul a b)) (bvmul ((_ extract 3 2) a) ((_ extract 3 2) b)))",
        "(= (bvneg (bvmul a a)) (bvmul a a))",
        "(= ((_ rotate_left 1) (bvmul a b)) (bvmul a ((_ rotate_left 1) b)))",
        "(= (bvmul a b) (bvmul a c))",
        "(= ((_ extract 1 0) (bvmul a b)) (bvmul ((_ extract 1 0) a) ((_ extract 1 0) b)))",
        "(= (bvmul #x2 a) (bvshl a #x1))",
        "(= (bvmul a a) a)",
        "(= (bvshl a b) a)",
        "(= (bvshl a b) (bvshl a c))",
        "(= (bvmul #x2 a) (bvmul #x4 a))",
        "(= (bvadd a b) (bvadd b a))",
        "(= (bvmul a (bvadd b c)) (bvadd (bvmul a b) (bvmul a c)))",
        "(= (bvashr (bvmul a b) #x1) (bvmul a (bvashr b #x1)))",
        "(= ((_ rotate_left 1) a) ((_ rotate_left 2) a))",
        "(= ((_ extract 3 2) a) ((_ extract 2 1) a))",
        "(= (bvlshr a b) (bvashr a b))",
        "(= (bvudiv a b) (bvurem a b))",
        "(= (bvsdiv a b) (bvudiv a b))",
        "(= (bvnot a) (bvneg a))",
        "(= (bvsub a b) (bvadd a b))",
    ] {
        refuse(formula, 4);
    }
    refuse("(= (bvneg a) b)", 1);
    refuse("(= (= a b) (= a c))", 4);
    let source = problem("(distinct (bvmul a b) (bvmul a c))", 4);
    let id = source.roots()[0].node;
    assert!(!accepted(
        &source,
        &group(&source, id),
        target(&source, &[id])
    ));
}

#[test]
fn distinct_with_equivalent_products_is_not_an_equality_group() {
    let source = problem("(distinct (bvmul a b) (bvmul b a))", 4);
    let id = source.roots()[0].node;
    assert!(!accepted(
        &source,
        &group(&source, id),
        target(&source, &[id])
    ));
}

#[test]
fn negated_distinct_with_equivalent_products_is_satisfiable() {
    let mut session = session("(not (distinct (bvmul a b) (bvmul b a)))", 32);
    assert_eq!(
        session.check(&[], CheckLimits::default()).unwrap(),
        CheckStatus::Sat
    );
}

#[test]
fn power_of_two_remainders_require_exact_low_bit_masks() {
    for (width, shift) in [(1, 0), (4, 2), (8, 7), (65, 64)] {
        let divisor = 1u128 << shift;
        let d = format!("(_ bv{divisor} {width})");
        let mask = format!("(_ bv{} {width})", divisor - 1);
        for formula in [
            format!("(= (bvurem a {d}) (bvand a {mask}))"),
            format!("(= (bvand (bvsub {d} (_ bv1 {width})) a) (bvurem a {d}))"),
        ] {
            let source = problem(&formula, width);
            let id = equality(&source);
            assert!(
                accepted(&source, &group(&source, id), target(&source, &[id])),
                "{formula}"
            );
            let mut session = session(&format!("(not {formula})"), width);
            assert_eq!(
                session.check(&[], CheckLimits::default()).unwrap(),
                CheckStatus::Unsat
            );
        }
    }
    for formula in [
        "(= (bvurem a #x0) (bvand a #x0))",
        "(= (bvurem a #x6) (bvand a #x5))",
        "(= (bvurem a #x4) (bvand a #xb))",
        "(= (bvurem a #x4) (bvand b #x3))",
        "(= (bvurem a #x4) (bvand a (bvsub #x4 #x2)))",
        "(= (bvurem a #x4) (bvand a (bvsub #x8 #x1)))",
        "(= (bvurem a b) (bvand a (bvsub b #x1)))",
        "(= (bvsrem a #x4) (bvand a #x3))",
    ] {
        refuse(formula, 4);
        let mut session = session(&format!("(not {formula})"), 4);
        assert_eq!(
            session.check(&[], CheckLimits::default()).unwrap(),
            CheckStatus::Sat,
            "{formula}"
        );
    }
}

#[test]
fn problems_without_identity_candidates_skip_fold_allocations() {
    for formula in [
        "(= a b)",
        "(= a a)",
        "(= (bvadd a b) (bvadd b a))",
        "(= (bvurem a b) c)",
        "(= (bvand a b) c)",
    ] {
        let source = problem(formula, 4);
        let control = control();
        let allocations = crate::engine::sat::tests::measured_allocations(|| {
            let result = super::fold(&source, &control, LIMIT).unwrap();
            assert!(std::ptr::eq(result.problem(), &source));
        });
        assert_eq!(allocations, 0, "{formula}");
    }
}

#[test]
fn each_product_opcode_keeps_the_fold_enabled() {
    for formula in [
        "(= (bvmul a b) (bvmul b a))",
        "(= (bvneg (bvneg a)) a)",
        "(= (bvshl a b) (bvshl a b))",
    ] {
        let source = problem(formula, 4);
        let id = equality(&source);
        let control = control();
        let result = super::fold(&source, &control, LIMIT).unwrap();
        assert_eq!(
            result
                .problem()
                .nodes()
                .iter()
                .find(|node| node.id == id)
                .unwrap()
                .kind,
            IrKind::Ground(Operator::BoolConst(true)),
            "{formula}"
        );
    }
}

#[test]
fn absent_product_opcodes_still_poll_and_obey_the_local_limit() {
    let source = problem("(= a b)", 4);
    let mut empty = Session::try_with_config(crate::query::SessionConfig {
        logic: crate::query::Logic::QfBv,
        proof_mode: crate::query::ProofMode::Disabled,
    })
    .unwrap();
    let snapshot = empty.prepare_query(&[], CheckLimits::default()).unwrap();
    let empty = bv_query::lower(&snapshot, &control()).unwrap().problem;
    assert!(empty.nodes().is_empty());
    let token = crate::query::CancellationToken::new();
    let stopped = CheckControl::new(&CheckLimits {
        cancellation: Some(token.clone()),
        timeout: None,
    });
    token.cancel();
    for source in [&source, &empty] {
        assert!(matches!(
            super::fold(source, &stopped, LIMIT),
            Err(crate::check_control::StopReason::Cancelled)
        ));
    }
    let control = control();
    let result = super::fold(&source, &control, 0).unwrap();
    assert!(std::ptr::eq(result.problem(), &source));
    assert!(control.poll().is_ok());
}

#[test]
fn shared_exponents_overflow_instead_of_wrapping_and_deep_products_do_not_recurse() {
    let mut formula = String::new();
    for depth in 0..64 {
        let (a, b) = if depth == 0 {
            ("a".to_owned(), "c".to_owned())
        } else {
            (format!("x{}", depth - 1), format!("y{}", depth - 1))
        };
        formula.push_str(&format!(
            "(let ((x{depth} (bvmul {a} {a})) (y{depth} (bvmul {b} {b}))) "
        ));
    }
    formula.push_str("(= x63 y63)");
    formula.push_str(&")".repeat(64));
    let source = problem(&formula, 4);
    let id = equality(&source);
    let mut prover = Prover::new(View(&source), &mut Work::new(&control(), LIMIT)).unwrap();
    assert_eq!(
        prover.equality(id, &mut Work::new(&control(), LIMIT)),
        Err(Error::Limit)
    );
    assert!(!accepted(
        &source,
        &group(&source, id),
        target(&source, &[id])
    ));
}

pub(in crate::engine::bv_preprocess) fn check_forged_groups() {
    let source = problem(PRODUCTS[0], 4);
    let id = equality(&source);
    for fault in 0..13 {
        let mut group = group(&source, id);
        let mut target = target(&source, &[id]);
        match fault {
            0 => group.epoch += 1,
            1 => group.roots[0].ordinal += 1,
            2 => group.equalities.push(id),
            3 => group.equalities.clear(),
            4 => {
                let foreign = source::foreign();
                group.equalities[0] = foreign;
            }
            5 => {
                target
                    .algebra_test_nodes()
                    .iter_mut()
                    .find(|n| n.id == id)
                    .unwrap()
                    .kind = IrKind::Ground(Operator::BoolConst(false))
            }
            6 => target.algebra_test_nodes()[0].width = std::num::NonZeroU32::new(1),
            7 => {
                let n = target
                    .algebra_test_nodes()
                    .iter_mut()
                    .find(|n| n.id == id)
                    .unwrap();
                n.arguments = vec![id].into();
            }
            8 => target.algebra_test_nodes()[0].id = id,
            9 => {
                let n = target
                    .algebra_test_nodes()
                    .iter_mut()
                    .find(|n| n.id == id)
                    .unwrap();
                n.constant = Some(std::sync::Arc::from([true]));
            }
            10 => target = source.clone(),
            11 => target.algebra_test_nodes()[0].kind = IrKind::BitVector(BvKind::Negate),
            12 => {
                let node = target
                    .algebra_test_nodes()
                    .iter_mut()
                    .find(|node| node.kind == IrKind::BitVector(BvKind::Shl))
                    .unwrap();
                node.arguments.swap(0, 1);
            }
            _ => unreachable!(),
        }
        assert!(!accepted(&source, &group, target), "fault {fault}");
    }
    let literal_source = problem(
        &format!("(and {} (= a #xf) (not (= a #x0)))", PRODUCTS[0]),
        4,
    );
    let literal_id = equality(&literal_source);
    let mut literal_target = target(&literal_source, &[literal_id]);
    literal_target
        .algebra_test_nodes()
        .iter_mut()
        .find(|node| node.constant.as_deref() == Some(&[true, true, true, true]))
        .unwrap()
        .constant = Some(std::sync::Arc::from([false; 4]));
    assert!(!accepted(
        &literal_source,
        &group(&literal_source, literal_id),
        literal_target
    ));
    let source = problem("(and (= (bvmul a b) (bvmul b a)) (= a c))", 4);
    let id = equality(&source);
    let mut target = target(&source, &[id]);
    let atom = target.algebra_test_atoms().first_mut().unwrap();
    atom.1 = AtomKind::Boolean(id);
    assert!(!accepted(&source, &group(&source, id), target));
}

mod source {
    pub(super) fn foreign() -> super::IrId {
        super::equality(&super::problem(super::PRODUCTS[0], 4))
    }
}

#[test]
fn wrong_source_width_and_malformed_opcode_arity_are_refused() {
    for fault in 0..5 {
        let mut source = problem(PRODUCTS[0], 4);
        let id = equality(&source);
        if fault == 0 {
            source.algebra_test_nodes()[0].width = std::num::NonZeroU32::new(1);
        }
        if fault == 1 {
            source
                .algebra_test_nodes()
                .iter_mut()
                .find(|n| n.id == id)
                .unwrap()
                .arguments = vec![id].into();
        }
        if fault == 2 {
            source
                .algebra_test_nodes()
                .iter_mut()
                .find(|n| n.kind == IrKind::BitVector(BvKind::Shl))
                .unwrap()
                .arguments = Box::new([]);
        }
        if fault == 3 {
            let n = source
                .algebra_test_nodes()
                .iter_mut()
                .find(|n| n.id == id)
                .unwrap();
            let mut args = n.arguments.to_vec();
            args.push(args[0]);
            n.arguments = args.into();
        }
        if fault == 4 {
            let word = source
                .nodes()
                .iter()
                .find(|node| node.kind == IrKind::BitVector(BvKind::Shl))
                .unwrap()
                .id;
            source
                .algebra_test_nodes()
                .iter_mut()
                .find(|node| node.id == word)
                .unwrap()
                .arguments = Box::new([]);
            source
                .algebra_test_nodes()
                .iter_mut()
                .find(|node| node.id == id)
                .unwrap()
                .arguments = vec![word, word].into();
        }
        assert!(!accepted(
            &source,
            &group(&source, id),
            target(&source, &[id])
        ));
    }
}

#[test]
fn local_limits_and_allocation_refusal_leave_no_accepted_prefix() {
    let source = problem(PRODUCTS[0], 4);
    let id = equality(&source);
    let fallback = super::fold(&source, &control(), 0).unwrap();
    assert!(std::ptr::eq(fallback.problem(), &source));
    let plain = problem("(= a b)", 4);
    let unchanged = super::fold(&plain, &control(), LIMIT).unwrap();
    assert!(std::ptr::eq(unchanged.problem(), &plain));
    let group = group(&source, id);
    let target = target(&source, &[id]);
    assert!(matches!(
        check(
            View(&source),
            View(&target),
            &group,
            &mut Work::new(&control(), 0)
        ),
        Err(Error::Limit)
    ));
    let result = crate::engine::sat::tests::refusing_allocations_from(1, || {
        check(
            View(&source),
            View(&target),
            &group,
            &mut Work::new(&control(), LIMIT),
        )
    });
    assert!(matches!(result, Err(Error::Allocation)));
    assert!(control().poll().is_ok());
}

#[test]
fn positive_models_and_push_pop_keep_original_identities_and_scopes() {
    let mut session = session(PRODUCTS[0], 4);
    assert_eq!(
        session.check(&[], CheckLimits::default()).unwrap(),
        CheckStatus::Sat
    );
    execute_text(
        &mut session,
        &format!("(push 1) (assert (not {}))", PRODUCTS[0]),
    );
    assert_eq!(
        session.check(&[], CheckLimits::default()).unwrap(),
        CheckStatus::Unsat
    );
    execute_text(&mut session, "(pop 1) (assert (not (= a b)))");
    assert_eq!(
        session.check(&[], CheckLimits::default()).unwrap(),
        CheckStatus::Sat
    );
    assert_eq!(
        session.check(&[], CheckLimits::default()).unwrap(),
        CheckStatus::Sat
    );
}

#[test]
fn forged_producer_descriptors_are_recomputed_before_admission() {
    let source = problem("(= (bvmul a b) (bvmul a c))", 4);
    let id = equality(&source);
    let arguments = &source
        .nodes()
        .iter()
        .find(|node| node.id == id)
        .unwrap()
        .arguments;
    let control = control();
    let mut work = Work::new(&control, LIMIT);
    let mut producer = Prover::new(View(&source), &mut work).unwrap();
    assert!(!producer.equality(id, &mut work).unwrap());
    producer
        .forge_descriptor(arguments[0], arguments[1], &mut work)
        .unwrap();
    assert!(producer.equality(id, &mut work).unwrap());
    assert!(!accepted(
        &source,
        &group(&source, id),
        target(&source, &[id])
    ));
}

#[test]
fn boolean_groups_changed_roots_and_stopped_checks_never_authorize_a_fold() {
    let source = problem("(= (= a b) (= a c))", 4);
    let id = source.roots()[0].node;
    assert!(!accepted(
        &source,
        &group(&source, id),
        target(&source, &[id])
    ));
    let source = problem(PRODUCTS[0], 4);
    let id = equality(&source);
    let mut guard = group(&source, id);
    guard.roots[0].node = source.nodes()[0].id;
    assert!(!accepted(&source, &guard, target(&source, &[id])));
    let changed = target(&source, &[id])
        .with_roots(Vec::new(), &control())
        .unwrap();
    assert!(!accepted(&source, &group(&source, id), changed));
    let token = crate::query::CancellationToken::new();
    let stopped = CheckControl::new(&CheckLimits {
        cancellation: Some(token.clone()),
        timeout: None,
    });
    token.cancel();
    assert!(super::fold(&source, &stopped, LIMIT).is_err());
    assert!(matches!(
        check(
            View(&source),
            View(&target(&source, &[id])),
            &group(&source, id),
            &mut Work::new(&stopped, LIMIT)
        ),
        Err(Error::Stopped(_))
    ));
}

#[test]
fn literal_comparisons_charge_their_full_payload() {
    let mut source = problem(
        "(and (= a #x00000000000000000000000000000000) (= b #x00000000000000000000000000000001) (= a b))",
        128,
    );
    let literals: Vec<_> = source
        .nodes()
        .iter()
        .filter(|node| node.constant.is_some())
        .map(|node| node.id)
        .collect();
    assert_eq!(literals.len(), 2);
    let id = source
        .nodes()
        .iter()
        .rev()
        .find(|node| node.kind == IrKind::Ground(Operator::Equal))
        .unwrap()
        .id;
    source
        .algebra_test_nodes()
        .iter_mut()
        .find(|node| node.id == id)
        .unwrap()
        .arguments = literals.into_boxed_slice();
    let control = control();
    let mut prover = Prover::new(View(&source), &mut Work::new(&control, LIMIT)).unwrap();
    assert_eq!(
        prover.equality(id, &mut Work::new(&control, 64)),
        Err(Error::Limit)
    );
}
