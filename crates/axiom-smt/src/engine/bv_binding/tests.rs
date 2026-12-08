use super::*;
use crate::command::{execute, CommandOutcomeKind};
use crate::engine::bv_query::{lower, LoweredQuery};
use crate::query::{CheckLimits, Logic, ProofMode, SessionConfig};
use crate::reader::{ReadOutcome, SExprReader};
use crate::session::Session;

const DECLARATIONS: &str = "(declare-fun x () (_ BitVec 8))(declare-fun y () (_ BitVec 8))\
    (declare-fun z () (_ BitVec 8))(declare-fun w () (_ BitVec 16))(declare-fun b () Bool)(declare-fun c () Bool)";

/// Scripts over `DECLARATIONS` that use every captured operator, both Boolean connectives and bit-vector operators.
const FAITHFUL: &[&str] = &[
    "(assert (and (not b) (or b c) (xor b c) (=> b c) (= b c) (distinct b c) (ite b c (not c)) true (not false)))",
    "(assert (= (concat x y) w))(assert (= ((_ extract 11 4) w) (bvnot x)))",
    "(assert (= (bvneg x) (bvand x y)))(assert (= (bvor x y) (bvxor x y)))(assert (= (bvnand x y) (bvnor x y)))\
     (assert (= (bvxnor x y) z))",
    "(assert (distinct (bvadd x y) (bvsub x y) (bvmul x y) (bvudiv x y) (bvurem x y) (bvsdiv x y) (bvsrem x y) (bvsmod x y)))",
    "(assert (distinct (bvshl x y) (bvlshr x y) (bvashr x y)))(assert (= (bvcomp x y) ((_ extract 0 0) z)))",
    "(assert (= ((_ repeat 2) x) ((_ zero_extend 8) y)))(assert (= ((_ sign_extend 8) z) w))",
    "(assert (distinct ((_ rotate_left 3) x) ((_ rotate_right 2) y)))",
    "(assert (or (bvult x y) (bvule x y) (bvugt x y) (bvuge x y) (bvslt x y) (bvsle x y) (bvsgt x y) (bvsge x y)))",
    "(assert (or (bvnego x) (bvuaddo x y) (bvsaddo x y) (bvusubo x y) (bvssubo x y) (bvumulo x y) (bvsmulo x y) (bvsdivo x y)))",
    "(assert (= (ite b x #x0f) #b00000001 (bvadd #xff y)))(assert (bvult x #x80))(assert (distinct x y z))",
];

/// Assertions of another meaning, each pair differing in one slip: an operator for its sibling, an index or a width
/// off by one, children swapped in a non-commutative operator, two declarations merged, a literal changed.
const DIFFERENT: &[(&str, &str)] = &[
    ("(bvult x y)", "(bvule x y)"),
    ("(bvult x y)", "(bvslt x y)"),
    ("(bvugt x y)", "(bvult x y)"),
    ("(= (bvudiv x y) z)", "(= (bvsdiv x y) z)"),
    ("(= (bvurem x y) z)", "(= (bvsrem x y) z)"),
    ("(= (bvsrem x y) z)", "(= (bvsmod x y) z)"),
    ("(= (bvlshr x y) z)", "(= (bvashr x y) z)"),
    ("(= (bvshl x y) z)", "(= (bvlshr x y) z)"),
    ("(= (bvadd x y) z)", "(= (bvsub x y) z)"),
    ("(= (bvand x y) z)", "(= (bvor x y) z)"),
    ("(= (bvnand x y) z)", "(= (bvnor x y) z)"),
    ("(= (bvxor x y) z)", "(= (bvxnor x y) z)"),
    ("(= (bvnot x) z)", "(= (bvneg x) z)"),
    (
        "(= ((_ rotate_left 1) x) z)",
        "(= ((_ rotate_right 1) x) z)",
    ),
    ("(= ((_ rotate_left 1) x) z)", "(= ((_ rotate_left 2) x) z)"),
    (
        "(= ((_ extract 3 0) x) ((_ extract 3 0) y))",
        "(= ((_ extract 4 1) x) ((_ extract 4 1) y))",
    ),
    (
        "(= ((_ extract 7 4) x) ((_ extract 3 0) y))",
        "(= ((_ extract 7 4) x) ((_ extract 4 1) y))",
    ),
    ("(= ((_ zero_extend 8) x) w)", "(= ((_ sign_extend 8) x) w)"),
    ("(= ((_ repeat 2) x) w)", "(= (concat x x) w)"),
    ("(= (bvsub x y) z)", "(= (bvsub y x) z)"),
    ("(= (concat x y) w)", "(= (concat y x) w)"),
    ("(bvult x y)", "(bvult y x)"),
    ("(= (bvshl x y) z)", "(= (bvshl y x) z)"),
    ("(bvult x y)", "(bvult x x)"),
    ("(= x #x01)", "(= x #x02)"),
    ("(= (ite b x y) z)", "(= (ite b y x) z)"),
    ("(=> b c)", "(=> c b)"),
    ("(distinct x y z)", "(distinct x y)"),
    ("(bvuaddo x y)", "(bvsaddo x y)"),
    ("(bvumulo x y)", "(bvsmulo x y)"),
    (
        "(= (bvcomp x y) ((_ extract 0 0) z))",
        "(= (bvcomp y x) ((_ extract 0 0) z))",
    ),
];

fn session() -> Session {
    let mut session = Session::try_with_config(SessionConfig {
        logic: Logic::QfBv,
        proof_mode: ProofMode::Disabled,
    })
    .unwrap();
    commands(&mut session, DECLARATIONS);
    session
}

fn commands(session: &mut Session, text: &str) {
    let mut reader = SExprReader::new("bv-binding.smt2");
    reader.feed(text.as_bytes()).unwrap();
    reader.finish();
    while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
        assert!(matches!(
            execute(session, form, CheckLimits::default()).unwrap().kind,
            CommandOutcomeKind::Applied(_)
        ));
    }
}

fn control() -> CheckControl {
    CheckControl::new(&CheckLimits::default())
}

/// The snapshot of `session`'s current query and its lowering.
fn captured(session: &mut Session) -> (QuerySnapshot, LoweredQuery) {
    let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
    let lowered = lower(&snapshot, &control()).unwrap();
    (snapshot, lowered)
}

/// The snapshot and lowering of `assertions` alone, in a fresh scope of `session`.
fn scoped(session: &mut Session, assertions: &str) -> (QuerySnapshot, LoweredQuery) {
    commands(session, "(push 1)");
    commands(session, assertions);
    let captured = captured(session);
    commands(session, "(pop 1)");
    captured
}

#[test]
fn every_captured_operator_binds_to_its_lowering() {
    for script in FAITHFUL {
        let mut session = session();
        commands(&mut session, script);
        let (snapshot, lowered) = captured(&mut session);
        assert_eq!(
            bind(&snapshot, &lowered.problem, &control()),
            Ok(()),
            "{script}"
        );
    }
}

#[test]
fn bit_vector_assertions_of_another_meaning_never_bind() {
    let mut session = session();
    for (first, second) in DIFFERENT {
        let first = format!("(assert {first})");
        let second = format!("(assert {second})");
        let (first_snapshot, first_lowered) = scoped(&mut session, &first);
        let (again_snapshot, again_lowered) = scoped(&mut session, &first);
        let (second_snapshot, second_lowered) = scoped(&mut session, &second);
        // The same assertion in another scope binds either way, so a refusal below is the slip's.
        assert_eq!(
            bind(&first_snapshot, &again_lowered.problem, &control()),
            Ok(()),
            "{first}"
        );
        assert_eq!(
            bind(&again_snapshot, &first_lowered.problem, &control()),
            Ok(()),
            "{first}"
        );
        assert_eq!(
            bind(&first_snapshot, &second_lowered.problem, &control()),
            Err(Unbound::Root(0)),
            "{first} lowered as {second}"
        );
        assert_eq!(
            bind(&second_snapshot, &first_lowered.problem, &control()),
            Err(Unbound::Root(0)),
            "{second} lowered as {first}"
        );
    }
}

#[test]
fn roots_bind_in_their_order_and_number() {
    let mut session = session();
    let (forward, forward_lowered) = scoped(&mut session, "(assert (bvult x y))(assert b)");
    let (backward, backward_lowered) = scoped(&mut session, "(assert b)(assert (bvult x y))");
    let (single, single_lowered) = scoped(&mut session, "(assert (bvult x y))");
    assert_eq!(bind(&forward, &forward_lowered.problem, &control()), Ok(()));
    assert_eq!(
        bind(&forward, &backward_lowered.problem, &control()),
        Err(Unbound::Root(0))
    );
    assert_eq!(
        bind(&backward, &forward_lowered.problem, &control()),
        Err(Unbound::Root(0))
    );
    assert_eq!(
        bind(&forward, &single_lowered.problem, &control()),
        Err(Unbound::Count {
            read: 2,
            lowered: 1
        })
    );
    assert_eq!(
        bind(&single, &forward_lowered.problem, &control()),
        Err(Unbound::Count {
            read: 1,
            lowered: 2
        })
    );
}

#[test]
fn a_literal_is_read_least_significant_bit_first_at_its_width() {
    let control = control();
    let mut poll = Poll {
        control: &control,
        steps: 0,
    };
    assert_eq!(
        literal_bits("6", 4, &mut poll).unwrap().as_deref(),
        Some(&[false, true, true, false][..])
    );
    assert_eq!(
        literal_bits("0", 2, &mut poll).unwrap().as_deref(),
        Some(&[false, false][..])
    );
    assert_eq!(
        literal_bits("15", 4, &mut poll).unwrap().as_deref(),
        Some(&[true; 4][..])
    );
    assert_eq!(literal_bits("16", 4, &mut poll).unwrap(), None);
    assert_eq!(literal_bits("-1", 4, &mut poll).unwrap(), None);
    assert_eq!(literal_bits("", 4, &mut poll).unwrap(), None);
}

#[test]
fn a_cancelled_check_stops_the_binding() {
    let mut session = session();
    commands(&mut session, FAITHFUL[3]);
    let (snapshot, lowered) = captured(&mut session);
    let token = crate::query::CancellationToken::new();
    token.cancel();
    let cancelled = CheckControl::new(&CheckLimits {
        timeout: None,
        cancellation: Some(token),
    });
    assert_eq!(
        bind(&snapshot, &lowered.problem, &cancelled),
        Err(Unbound::Stopped(StopReason::Cancelled))
    );
}
