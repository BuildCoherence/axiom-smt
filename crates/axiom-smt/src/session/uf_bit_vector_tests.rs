use super::*;
use crate::command::execute;
use crate::engine::uf_bv::{plant, Plant};
use crate::reader::{ReadOutcome, SExpr, SExprKind, SExprReader};

fn session(script: &str) -> Session {
    let mut session = Session::try_with_config(SessionConfig {
        logic: Logic::QfUfBv,
        proof_mode: ProofMode::Disabled,
    })
    .unwrap();
    let mut reader = SExprReader::new("uf-bit-vector.smt2");
    reader.feed(script.as_bytes()).unwrap();
    reader.finish();
    while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
        execute(&mut session, form, CheckLimits::default()).unwrap();
    }
    session
}

#[test]
fn the_dispatch_predicate_counts_live_functions_only() {
    let mut constants = session("(declare-const x (_ BitVec 4))");
    let snapshot = constants
        .prepare_query(&[], CheckLimits::default())
        .unwrap();
    assert!(!has_functions(&snapshot));
    let control = CheckControl::new(&CheckLimits::default());
    let mut functions = session("(declare-fun g ((_ BitVec 4)) Bool)");
    let snapshot = functions
        .prepare_query(&[], CheckLimits::default())
        .unwrap();
    assert!(has_functions(&snapshot));
    assert!(matches!(
        bv_query::lower(&snapshot, &control),
        Err(bv_query::Error::Unsupported(_))
    ));
}

#[test]
fn a_planted_template_fault_rejects_a_function_refutation_then_recovers() {
    let mut session = session(
        "(declare-fun f ((_ BitVec 4)) (_ BitVec 4))(declare-const x (_ BitVec 4))
        (declare-const y (_ BitVec 4))(assert (= x y))(assert (distinct (f x) (f y)))",
    );
    crate::engine::bv_compose::plant_public_template_fault();
    assert_eq!(
        session.check(&[], CheckLimits::default()).unwrap(),
        CheckStatus::Unknown(UnknownReason::CertificateRejected)
    );
    assert_eq!(
        session.check(&[], CheckLimits::default()).unwrap(),
        CheckStatus::Unsat
    );
}

#[test]
fn printed_tables_decide_a_function_model() {
    let mut session = session(
        "(declare-fun f ((_ BitVec 4)) (_ BitVec 4))(declare-fun h ((_ BitVec 4)) (_ BitVec 4))
        (declare-const x (_ BitVec 4))(assert (= (f x) #x1))(assert (= (h x) #x2))",
    );
    assert_eq!(
        session.check(&[], CheckLimits::default()).unwrap(),
        CheckStatus::Sat
    );
    let handle = session.current_model_handle().unwrap();
    let model = session.serialize_model(handle).unwrap();
    assert!(
        model.contains("(define-fun |f| ((x!0 (_ BitVec 4))) (_ BitVec 4)"),
        "{model}"
    );
    assert!(model.contains("#b0001"), "{model}");
    assert!(model.contains("#b0010"), "{model}");
}

/// A control whose clock reports the deadline from its `stop_at`-th poll on, with the poll count.
fn stopping_at(stop_at: usize) -> (CheckControl, std::rc::Rc<std::cell::Cell<usize>>) {
    let calls = std::rc::Rc::new(std::cell::Cell::new(0));
    let observed = std::rc::Rc::clone(&calls);
    let control = CheckControl::with_test_clock(
        &CheckLimits {
            timeout: Some(std::time::Duration::from_secs(1)),
            cancellation: None,
        },
        move || {
            observed.set(observed.get() + 1);
            if observed.get() >= stop_at {
                std::time::Duration::from_secs(1)
            } else {
                std::time::Duration::ZERO
            }
        },
    );
    (control, calls)
}

/// Stops the route at every poll of its lowering, binding check, abstraction, reduction check,
/// composition and model gate in turn: each stop is a timeout, never another answer, and a later
/// unbounded check still decides.
fn stops_at_every_poll(script: &str, expected: CheckStatus) {
    let mut session = session(script);
    let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
    let (control, calls) = stopping_at(usize::MAX);
    let mut stats = CheckStats::default();
    assert!(matches!(
        propose(snapshot.clone(), &control, &mut stats),
        Ok(FinalDecision::Proposed(_))
    ));
    let polls = calls.get();
    assert!(polls > 1);
    for stop_at in 1..=polls {
        let (control, _) = stopping_at(stop_at);
        match propose(snapshot.clone(), &control, &mut CheckStats::default()) {
            Err(ProducerFailure::Stopped(StopReason::TimedOut)) => {}
            Ok(FinalDecision::Proposed(proposed)) => assert!(
                matches!(
                    (&proposed.kind, &expected),
                    (ResultKind::Sat(_), CheckStatus::Sat)
                        | (ResultKind::BitVectorUnsat(_), CheckStatus::Unsat)
                ),
                "stop at poll {stop_at} of {polls} gave another answer"
            ),
            _ => panic!("stop at poll {stop_at} of {polls} was not a timeout"),
        }
    }
    assert_eq!(
        session.check(&[], CheckLimits::default()).unwrap(),
        expected
    );
}

#[test]
fn a_stop_at_any_poll_of_the_route_is_a_timeout_and_the_next_check_decides() {
    stops_at_every_poll(
        "(declare-fun f ((_ BitVec 4)) (_ BitVec 4))(declare-const x (_ BitVec 4))
        (declare-const y (_ BitVec 4))(assert (= x y))(assert (distinct (f x) (f y)))",
        CheckStatus::Unsat,
    );
    stops_at_every_poll(
        "(declare-fun f ((_ BitVec 4)) (_ BitVec 4))(declare-const x (_ BitVec 4))
        (declare-const y (_ BitVec 4))(assert (distinct (f x) (f y)))",
        CheckStatus::Sat,
    );
}

const WORD1: &str = "(Array (_ BitVec 1) (_ BitVec 1))";
const WORD4: &str = "(Array (_ BitVec 4) (_ BitVec 4))";

fn session_in(logic: Logic) -> Session {
    Session::try_with_config(SessionConfig {
        logic,
        proof_mode: ProofMode::Disabled,
    })
    .unwrap()
}

/// Applies every command of `script`; false at the first one refused.
fn feed(session: &mut Session, script: &str) -> bool {
    let mut reader = SExprReader::new("arrays.smt2");
    reader.feed(script.as_bytes()).unwrap();
    reader.finish();
    while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
        if execute(session, form, CheckLimits::default()).is_err() {
            return false;
        }
    }
    true
}

/// The answer to `script`, or none when one of its commands is refused.
fn outside(logic: Logic, script: &str) -> Option<CheckStatus> {
    let mut session = session_in(logic);
    feed(&mut session, script).then(|| session.check(&[], CheckLimits::default()).unwrap())
}

fn check(logic: Logic, script: &str) -> CheckStatus {
    let mut session = session_in(logic);
    assert!(feed(&mut session, script), "{script}");
    session.check(&[], CheckLimits::default()).unwrap()
}

fn declare(names: &[&str], sort: &str) -> String {
    names
        .iter()
        .map(|name| format!("(declare-fun {name} () {sort})"))
        .collect()
}

fn overwritten_index_range() -> String {
    let mut script =
        declare(&["a"], "(Array (_ BitVec 8) (_ BitVec 1))") + "(declare-fun i () (_ BitVec 8))";
    let mut array = String::from("a");
    for index in 0..=128 {
        array = format!("(store {array} (_ bv{index} 8) #b0)");
    }
    script += &format!("(assert (bvule i (_ bv128 8)))(assert (= (select {array} i) #b1))");
    script
}

#[test]
fn dense_literal_reads_constrain_only_the_matching_symbolic_index() {
    let mut script = declare(&["a"], "(Array (_ BitVec 8) (_ BitVec 1))")
        + "(declare-fun i () (_ BitVec 8))(assert (= (select a i) #b1))";
    for index in 0..128 {
        script.push_str(&format!("(assert (= (select a (_ bv{index} 8)) #b0))"));
    }
    for (last, expected) in [(127, CheckStatus::Unsat), (128, CheckStatus::Sat)] {
        let query = format!("{script}(assert (bvule i (_ bv{last} 8)))");
        assert_eq!(check(Logic::QfAbv, &query), expected);
    }
}

#[test]
fn strided_reads_respect_offsets_after_index_truncation() {
    let mut script =
        declare(&["a"], "(Array (_ BitVec 8) (_ BitVec 1))") + "(declare-fun i () (_ BitVec 6))";
    for index in 0..256 {
        let bit = u8::from(index % 4 == 3);
        script.push_str(&format!("(assert (= (select a (_ bv{index} 8)) #b{bit}))"));
    }
    for (offset, expected) in [(3, CheckStatus::Unsat), (2, CheckStatus::Sat)] {
        let query = format!(
            "{script}(assert (= (select a (bvadd (_ bv{offset} 8) \
             ((_ extract 7 0) (bvmul (_ bv4 64) ((_ zero_extend 58) i))))) #b0))"
        );
        assert_eq!(check(Logic::QfAbv, &query), expected);
    }
}

#[test]
fn reads_on_distinct_store_branches_agree_only_at_an_unmodified_base_cell() {
    let branches = declare(&["a"], WORD4)
        + "(declare-fun i () (_ BitVec 4))(declare-fun j () (_ BitVec 4))
           (assert (= i j))
           (assert (= (select (store a #x1 #x4) i) #x4))
           (assert (= (select (store (store a #x2 #x5) #x3 #x6) j) #x5))";
    for (index, expected) in [
        ("#x0", CheckStatus::Unsat),
        ("#x1", CheckStatus::Sat),
        ("#x2", CheckStatus::Sat),
        ("#x3", CheckStatus::Unsat),
    ] {
        let script = format!("{branches}(assert (= i {index}))");
        assert_eq!(check(Logic::QfAbv, &script), expected, "{script}");
    }
}

#[test]
fn public_array_refinement_crosses_the_private_round_limit() {
    let script = overwritten_index_range();
    assert_eq!(check(Logic::QfAbv, &script), CheckStatus::Unsat);
    assert_eq!(check(Logic::QfAufbv, &script), CheckStatus::Unsat);
}

#[test]
fn public_array_refinement_keeps_cancellation_effective() {
    let mut session = session_in(Logic::QfAbv);
    assert!(feed(&mut session, &overwritten_index_range()));
    let cancelled = crate::query::CancellationToken::new();
    cancelled.cancel();
    assert_eq!(
        session.check(
            &[],
            CheckLimits {
                timeout: None,
                cancellation: Some(cancelled),
            },
        ),
        Ok(CheckStatus::Unknown(UnknownReason::Stopped(
            StopReason::Cancelled
        )))
    );
}

fn h1a() -> String {
    declare(&["a", "b", "c"], WORD4)
        + "(declare-fun j () (_ BitVec 4))(assert (= (select c j) #x3))
        (assert (= (select a #x3) (select b #x3)))(assert (not (= a b)))"
}

fn h1b() -> String {
    declare(&["a", "b"], WORD4)
        + "(declare-fun i () (_ BitVec 4))(assert (= (select a i) (select b i)))
        (assert (not (= a b)))"
}

fn h1c() -> String {
    declare(&["a"], "(Array (_ BitVec 1) Bool)")
        + &declare(&["b", "c"], WORD1)
        + "(assert (select a #b0))(assert (not (= b c)))"
}

fn h2() -> String {
    declare(&["a", "b"], WORD4) + "(assert (not (= a b)))"
}

fn path_anchor() -> String {
    declare(&["a", "b", "x"], WORD1)
        + "(declare-fun i () (_ BitVec 1))(assert (= a b))(assert (= (select x i) #b0))
        (assert (= (select b i) #b1))"
}

fn ite_slot() -> String {
    declare(&["a", "b"], WORD1)
        + "(declare-fun c () Bool)(declare-fun i () (_ BitVec 1))(assert c)
        (assert (= (select a i) #b0))(assert (= (select b i) #b1))
        (assert (= (select (ite c a b) i) #b0))"
}

fn witness_width() -> String {
    declare(&["a", "b"], "(Array (_ BitVec 2) (_ BitVec 1))")
        + "(assert (= (select a #b00) (select b #b00)))(assert (= (select a #b01) (select b #b01)))
        (assert (not (= a b)))"
}

fn distinct_pair() -> String {
    declare(&["a", "b"], WORD1)
        + "(assert (distinct a b))(assert (not (= (select a #b0) (select b #b0))))"
}

#[test]
fn the_design_review_scripts_decide_as_both_references_do() {
    let full_cover = declare(&["a", "b"], "(Array (_ BitVec 1) (_ BitVec 4))")
        + "(declare-fun x () (_ BitVec 4))(declare-fun y () (_ BitVec 4))
        (assert (not (= (store (store a #b0 x) #b1 y) (store (store b #b0 x) #b1 y))))";
    let store_access = declare(&["a", "b"], WORD4)
        + "(declare-fun i () (_ BitVec 4))(declare-fun x () (_ BitVec 4))
        (declare-fun y () (_ BitVec 4))(assert (= (store a i x) (store b i y)))
        (assert (not (= x y)))";
    let self_store =
        declare(&["a"], WORD4) + "(declare-fun i () (_ BitVec 4))(assert (= a (store a i #x5)))";
    for (script, expected) in [
        (h1a(), CheckStatus::Sat),
        (h1b(), CheckStatus::Sat),
        (h1c(), CheckStatus::Sat),
        (h2(), CheckStatus::Sat),
        (path_anchor(), CheckStatus::Sat),
        (ite_slot(), CheckStatus::Sat),
        (witness_width(), CheckStatus::Sat),
        (self_store, CheckStatus::Sat),
        (full_cover, CheckStatus::Unsat),
        (store_access, CheckStatus::Unsat),
    ] {
        assert_eq!(check(Logic::QfAbv, &script), expected, "{script}");
    }
}

/// A read through an ite refutes only with the branch condition as its premise, in either branch.
#[test]
fn a_read_through_either_ite_branch_refutes_under_its_condition() {
    let ite =
        declare(&["a", "b"], WORD4) + "(declare-fun c () Bool)(declare-fun i () (_ BitVec 4))";
    for (condition, branch) in [("c", "a"), ("(not c)", "b")] {
        let script = format!(
            "{ite}(assert {condition})(assert (= (select {branch} i) #x1))
            (assert (= (select (ite c a b) i) #x2))"
        );
        assert_eq!(check(Logic::QfAbv, &script), CheckStatus::Unsat, "{script}");
        let sat = format!(
            "{ite}(assert (= (select {branch} i) #x1))(assert (= (select (ite c a b) i) #x2))"
        );
        assert_eq!(check(Logic::QfAbv, &sat), CheckStatus::Sat, "{sat}");
    }
}

#[test]
fn an_array_distinct_is_refused_before_any_answer() {
    for script in [
        declare(&["a", "b", "c", "d", "e"], WORD1) + "(assert (distinct a b c d e))",
        declare(&["a", "b", "c"], WORD1)
            + "(assert (not (distinct a b c)))(assert (distinct a b))(assert (distinct b c))",
    ] {
        assert_eq!(
            check(Logic::QfAbv, &script),
            CheckStatus::Unknown(UnknownReason::IncompleteReasoning),
            "{script}"
        );
    }
}

/// Each planted producer fault is refused by the reduction checker; with the refusing check
/// removed, each one answers unsat on a satisfiable script.
#[test]
fn every_planted_array_fault_is_a_rejected_certificate() {
    let sat = CheckStatus::Sat;
    for (fault, script, unplanted) in [
        (Plant::MergedWitnessReads, h2(), sat),
        (Plant::WitnessIsSelect, h1a(), sat),
        (Plant::WitnessReadsAreSelects, h1b(), sat),
        (Plant::LeafIsSelect, h1c(), sat),
        (Plant::WrongSide, h2(), sat),
        (
            Plant::DistinctAsEqual,
            distinct_pair(),
            CheckStatus::Unknown(UnknownReason::IncompleteReasoning),
        ),
        (Plant::UnanchoredPath, path_anchor(), sat),
        (Plant::IteSlot, ite_slot(), sat),
        (Plant::NarrowWitness, witness_width(), sat),
        (Plant::WitnessIsOriginal, h1b(), sat),
    ] {
        let mut session = session_in(Logic::QfAbv);
        assert!(feed(&mut session, &script));
        plant(Some(fault));
        let planted = session.check(&[], CheckLimits::default());
        plant(None);
        assert_eq!(
            planted.unwrap(),
            CheckStatus::Unknown(UnknownReason::CertificateRejected),
            "{fault:?}"
        );
        assert_eq!(
            session.check(&[], CheckLimits::default()).unwrap(),
            unplanted,
            "{fault:?}"
        );
    }
}

#[test]
fn forms_outside_the_route_answer_unknown_or_are_refused() {
    let unknown = CheckStatus::Unknown(UnknownReason::IncompleteReasoning);
    let nested = format!("(Array (_ BitVec 2) {WORD4})");
    assert_eq!(
        check(
            Logic::QfAbv,
            &(declare(&["m"], &nested) + "(assert (= (select (select m #b00) #x0) #x1))")
        ),
        unknown
    );
    assert_eq!(
        check(
            Logic::QfAufbv,
            &(declare(&["a"], WORD4)
                + &format!("(declare-fun f ({WORD4}) (_ BitVec 4))")
                + "(assert (= (f a) #x1))")
        ),
        unknown
    );
    assert_eq!(
        check(
            Logic::QfAufbv,
            &format!("(declare-fun g ((_ BitVec 4)) {WORD4})(assert (= (select (g #x0) #x0) #x1))")
        ),
        unknown
    );
    assert!(matches!(
        outside(
            Logic::QfAufbv,
            "(declare-sort U 0)(declare-fun u () U)(declare-fun h (U) (_ BitVec 4))
            (assert (= (h u) #x1))"
        ),
        None | Some(CheckStatus::Unknown(UnknownReason::IncompleteReasoning))
    ));
    let mut session = session_in(Logic::QfAbv);
    assert!(!feed(
        &mut session,
        &(declare(&["a"], WORD4) + &format!("(assert (= a ((as const {WORD4}) #x0)))"))
    ));
    assert!(matches!(
        Session::try_with_config(SessionConfig {
            logic: Logic::QfAbv,
            proof_mode: ProofMode::Enabled,
        }),
        Err(SessionError::UnsupportedProofLogic(Logic::QfAbv))
    ));
}

#[test]
fn defined_functions_lets_and_scopes_elaborate_arrays() {
    let functions = declare(&["a"], WORD4)
        + "(declare-fun i () (_ BitVec 4))"
        + &format!(
            "(define-fun rd ((m {WORD4}) (k (_ BitVec 4))) (_ BitVec 4) (select m k))
            (define-fun wr ((m {WORD4}) (k (_ BitVec 4)) (v (_ BitVec 4))) {WORD4} (store m k v))"
        );
    assert_eq!(
        check(
            Logic::QfAbv,
            &(functions.clone() + "(assert (= (rd (wr a i #x5) i) #x5))")
        ),
        CheckStatus::Sat
    );
    assert_eq!(
        check(
            Logic::QfAbv,
            &(functions + "(assert (not (= (rd (wr a i #x5) i) #x5)))")
        ),
        CheckStatus::Unsat
    );
    let lets =
        declare(&["a"], WORD4) + "(declare-fun i () (_ BitVec 4))(declare-fun j () (_ BitVec 4))";
    assert_eq!(
        check(
            Logic::QfAbv,
            &(lets.clone() + "(assert (let ((s (store a i #x1))) (= (select s j) #x2)))")
        ),
        CheckStatus::Sat
    );
    assert_eq!(
        check(
            Logic::QfAbv,
            &(lets + "(assert (let ((s (store a i #x1))) (not (= (select s i) #x1))))")
        ),
        CheckStatus::Unsat
    );
    let mut session = session_in(Logic::QfAufbv);
    let scoped = declare(&["a"], WORD4) + "(declare-fun f ((_ BitVec 4)) (_ BitVec 4))";
    assert!(feed(
        &mut session,
        &format!("(push 1){scoped}(assert (not (= (f (select a #x0)) (f (select a #x0)))))")
    ));
    assert_eq!(
        session.check(&[], CheckLimits::default()).unwrap(),
        CheckStatus::Unsat
    );
    assert!(feed(
        &mut session,
        &format!("(pop 1){scoped}(assert (= (f (select a #x0)) #x1))")
    ));
    assert_eq!(
        session.check(&[], CheckLimits::default()).unwrap(),
        CheckStatus::Sat
    );
}

#[test]
fn a_printed_array_is_a_store_chain_over_a_typed_zero_without_roles() {
    let mut session = session_in(Logic::QfAbv);
    assert!(feed(
        &mut session,
        &(declare(&["a"], WORD4)
            + "(declare-fun i () (_ BitVec 4))(assert (= a (store a i #x5)))
            (assert (= (select a #x3) #x7))(assert (distinct i #x3))")
    ));
    assert_eq!(
        session.check(&[], CheckLimits::default()).unwrap(),
        CheckStatus::Sat
    );
    let handle = session.current_model_handle().unwrap();
    let model = session.serialize_model(handle).unwrap();
    assert!(
        model.contains(&format!("(define-fun |a| () {WORD4} (store (store ")),
        "{model}"
    );
    fn list(form: &SExpr) -> &[SExpr] {
        let SExprKind::List(items) = &form.kind else {
            panic!("expected a model list");
        };
        items
    }
    fn atom(form: &SExpr) -> &str {
        let SExprKind::Atom(token) = &form.kind else {
            panic!("expected a model atom");
        };
        &token.text
    }
    fn word(form: &SExpr) -> u8 {
        let text = atom(form);
        assert_eq!(text.len(), 6);
        u8::from_str_radix(text.strip_prefix("#b").unwrap(), 2).unwrap()
    }
    let mut reader = SExprReader::new("array-model.smt2");
    reader.feed(model.as_bytes()).unwrap();
    reader.finish();
    let ReadOutcome::Item(printed) = reader.next_form().unwrap() else {
        panic!("expected a model");
    };
    assert!(matches!(reader.next_form().unwrap(), ReadOutcome::Eof));
    let definition = |name| {
        &list(
            list(&printed)
                .iter()
                .find(|definition| atom(&list(definition)[1]) == name)
                .unwrap(),
        )[4]
    };
    let index = word(definition("i"));
    let mut array = definition("a");
    let mut rows = Vec::new();
    loop {
        let fields = list(array);
        if fields.len() != 4
            || !matches!(&fields[0].kind, SExprKind::Atom(token) if token.text == "store")
        {
            break;
        }
        rows.push((word(&fields[2]), word(&fields[3])));
        array = &fields[1];
    }
    assert_eq!(
        &model[array.span.start..array.span.end],
        format!("((as const {WORD4}) #b0000)"),
        "{model}"
    );
    let row_at = |index| rows.iter().find(|row| row.0 == index).map(|row| row.1);
    assert_ne!(index, 3);
    assert_eq!(row_at(index), Some(5), "{model}");
    assert_eq!(row_at(3), Some(7), "{model}");
    assert!(model.contains(" #b0011 #b0111)"), "{model}");
    assert!(!model.contains('@'), "{model}");
}

/// A stop at every poll of the array route is a timeout, never another answer.
#[test]
fn a_stop_at_any_poll_of_the_array_route_is_a_timeout() {
    for (script, sat) in [(h1b(), true), (ite_slot(), true), {
        let unsat = declare(&["a"], WORD4)
            + "(declare-fun i () (_ BitVec 4))(assert (not (= (select (store a i #x1) i) #x1)))";
        (unsat, false)
    }] {
        let mut session = session_in(Logic::QfAbv);
        assert!(feed(&mut session, &script));
        let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
        let roles = session.captured_arrays(&snapshot);
        assert!(!roles.is_empty());
        let calls = std::rc::Rc::new(std::cell::Cell::new(0usize));
        let control = counting(&calls, usize::MAX);
        assert!(matches!(
            propose_arrays(
                snapshot.clone(),
                roles.clone(),
                &control,
                &mut CheckStats::default()
            ),
            Ok(FinalDecision::Proposed(_))
        ));
        let polls = calls.get();
        assert!(polls > 1);
        for stop_at in 1..=polls {
            let control = counting(&std::rc::Rc::new(std::cell::Cell::new(0)), stop_at);
            match propose_arrays(
                snapshot.clone(),
                roles.clone(),
                &control,
                &mut CheckStats::default(),
            ) {
                Err(ProducerFailure::Stopped(StopReason::TimedOut)) => {}
                Ok(FinalDecision::Proposed(proposed)) => assert!(
                    matches!(
                        (&proposed.kind, sat),
                        (ResultKind::Sat(_), true) | (ResultKind::BitVectorUnsat(_), false)
                    ),
                    "stop at poll {stop_at} of {polls} gave another answer"
                ),
                _ => panic!("stop at poll {stop_at} of {polls} was not a timeout"),
            }
        }
    }
}

fn counting(calls: &std::rc::Rc<std::cell::Cell<usize>>, stop_at: usize) -> CheckControl {
    let observed = std::rc::Rc::clone(calls);
    CheckControl::with_test_clock(
        &CheckLimits {
            timeout: Some(std::time::Duration::from_secs(1)),
            cancellation: None,
        },
        move || {
            observed.set(observed.get() + 1);
            if observed.get() >= stop_at {
                std::time::Duration::from_secs(1)
            } else {
                std::time::Duration::ZERO
            }
        },
    )
}
