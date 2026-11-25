use super::*;
use crate::command::{execute, AppliedCommand, CommandOutcome, CommandOutcomeKind};
use crate::reader::{ReadOutcome, SExpr, SExprReader};

fn form(text: &str) -> SExpr {
    let mut reader = SExprReader::new("bit-vector.smt2");
    reader.feed(text.as_bytes()).unwrap();
    reader.finish();
    let ReadOutcome::Item(form) = reader.next_form().unwrap() else {
        panic!("one form")
    };
    form
}

#[test]
fn rejected_commands_restore_every_bv_store_and_the_next_command_reuses_it() {
    let mut session = Session::try_with_config(SessionConfig {
        logic: Logic::QfBv,
        proof_mode: ProofMode::Disabled,
    })
    .unwrap();
    session.declare("p", &[], session.bool_sort()).unwrap();
    for text in [
        "(assert (! (= #b0 #b0) :named p))",
        "(check-sat-assuming (#b0))",
    ] {
        let before = (
            session.context.bit_vector_checkpoint(),
            session.stats(),
            session.query_generation(),
        );
        assert!(
            execute(&mut session, form(text), CheckLimits::default()).is_err(),
            "{text}"
        );
        assert_eq!(
            (
                session.context.bit_vector_checkpoint(),
                session.stats(),
                session.query_generation()
            ),
            before,
            "{text}"
        );
    }
    execute(
        &mut session,
        form("(assert (= #b0 #b0))"),
        CheckLimits::default(),
    )
    .unwrap();
    assert_eq!(
        session.check(&[], CheckLimits::default()).unwrap(),
        CheckStatus::Sat
    );
}

#[test]
fn reusing_a_bv_operation_validates_arity_and_each_ordered_sort() {
    let mut session = Session::try_with_config(SessionConfig {
        logic: Logic::QfBv,
        proof_mode: ProofMode::Disabled,
    })
    .unwrap();
    let x = session.bit_vector_literal("1", 2).unwrap();
    let y = session.bit_vector_literal("1", 3).unwrap();
    let concatenated = session
        .bit_vector_apply(BitVectorOperator::Concat, &[x, y])
        .unwrap();
    let operator = session.term(concatenated).unwrap().operator;
    for arguments in [vec![], vec![x], vec![y, x], vec![x, x], vec![y, y]] {
        let before = (session.context.bit_vector_checkpoint(), session.stats());
        assert!(session.construct(operator, &arguments).is_err());
        assert_eq!(
            (session.context.bit_vector_checkpoint(), session.stats()),
            before
        );
    }
    assert_eq!(session.construct(operator, &[x, y]).unwrap(), concatenated);
}

#[test]
fn internal_bv_operation_plans_refuse_invalid_arity_and_foreign_sorts() {
    let mut session = Session::try_with_config(SessionConfig {
        logic: Logic::QfBv,
        proof_mode: ProofMode::Disabled,
    })
    .unwrap();
    let uf = session.context.fresh_sort("U").unwrap();
    session.active_sorts.insert(uf);
    let before = session.context.bit_vector_checkpoint();
    assert!(session
        .context
        .bit_vector_operation(BitVectorOperator::Add, &[])
        .is_err());
    assert!(session.prepared_bit_vector_sort(uf).is_err());
    assert!(session
        .context
        .bit_vector_operation(BitVectorOperator::Equal, &[uf, uf])
        .is_err());
    assert_eq!(session.context.bit_vector_checkpoint(), before);
}

#[test]
fn assertion_entry_points_reject_non_boolean_bv_before_interning() {
    for borrowed in [false, true] {
        let mut session = Session::try_with_config(SessionConfig {
            logic: Logic::QfBv,
            proof_mode: ProofMode::Disabled,
        })
        .unwrap();
        let before = (
            session.context.bit_vector_checkpoint(),
            session.stats(),
            session.query_generation(),
        );
        let original = form("#b1");
        let result = if borrowed {
            let syntax = crate::reader::Syntax::from_tree(&original);
            crate::elaboration::elaborate_assertion_node(&mut session, syntax.root())
        } else {
            crate::elaboration::elaborate_assertion(&mut session, original)
        };
        assert!(result.is_err(), "borrowed: {borrowed}");
        assert_eq!(
            (
                session.context.bit_vector_checkpoint(),
                session.stats(),
                session.query_generation()
            ),
            before,
            "borrowed: {borrowed}"
        );
    }
}

fn bit_vector_config() -> SessionConfig {
    SessionConfig {
        logic: Logic::QfBv,
        proof_mode: ProofMode::Disabled,
    }
}

fn run(session: &mut Session, text: &str) -> Result<CommandOutcome, crate::command::CommandError> {
    execute(session, form(text), CheckLimits::default())
}

fn memout() -> CheckStatus {
    CheckStatus::Unknown(UnknownReason::Stopped(StopReason::ResourceExhausted(
        crate::check_control::ResourceKind::Memory,
    )))
}

#[test]
fn shared_definition_calls_are_lowered_once_per_definition_and_argument_terms() {
    let mut session = Session::try_with_config(bit_vector_config()).unwrap();
    run(&mut session, "(declare-const x (_ BitVec 8))").unwrap();
    run(&mut session, "(define-fun d0 () (_ BitVec 8) x)").unwrap();
    run(&mut session, "(define-fun d1 () (_ BitVec 8) (bvnot x))").unwrap();
    // Each level names the two before it, so a walk that expands every call visits Fibonacci many bodies.
    for level in 2..=60 {
        let text = format!(
            "(define-fun d{level} () (_ BitVec 8) (bvadd d{} d{}))",
            level - 1,
            level - 2
        );
        run(&mut session, &text).unwrap();
    }
    run(
        &mut session,
        "(define-fun inc ((y (_ BitVec 8))) (_ BitVec 8) (bvadd y #x01))",
    )
    .unwrap();

    // One step for d0's symbol, two for d1's body, and one addition per later level.
    let twenty = crate::elaboration::elaborate(&mut session, form("d20")).unwrap();
    assert_eq!(twenty.steps.len(), 22);

    let mut chain = String::from("(let ((a0 x)) (let ((a1 (bvnot x)))");
    for level in 2..=60 {
        chain.push_str(&format!(
            " (let ((a{level} (bvadd a{} a{})))",
            level - 1,
            level - 2
        ));
    }
    chain.push_str(" a60");
    chain.push_str(&")".repeat(61));
    let shared = crate::elaboration::elaborate(&mut session, form("d60")).unwrap();
    let direct = crate::elaboration::elaborate(&mut session, form(&chain)).unwrap();
    assert_eq!(shared.term, direct.term);

    let calls =
        crate::elaboration::elaborate(&mut session, form("(bvadd (inc x) (inc (bvnot x)))"))
            .unwrap();
    let inlined = crate::elaboration::elaborate(
        &mut session,
        form("(bvadd (bvadd x #x01) (bvadd (bvnot x) #x01))"),
    )
    .unwrap();
    assert_eq!(calls.term, inlined.term);
}

#[test]
fn assertions_and_definitions_beyond_the_former_node_cap_are_admitted() {
    let conjunction = format!("(and{})", " (= x x)".repeat(140_000));
    let mut session = Session::try_with_config(bit_vector_config()).unwrap();
    run(&mut session, "(declare-const x (_ BitVec 8))").unwrap();
    run(&mut session, &format!("(assert {conjunction})")).unwrap();
    run(
        &mut session,
        &format!("(define-fun big () Bool {conjunction})"),
    )
    .unwrap();
    run(&mut session, "(assert big)").unwrap();
    assert_eq!(session.assertions().count(), 2);
}

#[test]
fn a_memory_stop_while_lowering_withholds_the_assertion_until_its_level_is_popped() {
    use std::sync::atomic::Ordering;
    let governor = crate::__runtime::MemoryGovernor::with_main_thread_pressure_reader(
        crate::__runtime::AccountingScope::ProcessOnly,
        || Ok(false),
    );
    let resources = governor.resources();
    let pressure = resources.pressure_flag();
    let mut session = Session::try_with_runtime(bit_vector_config(), resources).unwrap();
    run(&mut session, "(declare-const x (_ BitVec 8))").unwrap();
    run(&mut session, "(push 1)").unwrap();
    let generation = session.query_generation();
    pressure.store(crate::__runtime::PRESSURE, Ordering::Relaxed);
    let outcome = run(&mut session, "(assert (= x x))");
    pressure.store(0, Ordering::Relaxed);
    assert!(matches!(
        outcome.map(|outcome| outcome.kind),
        Ok(CommandOutcomeKind::Applied(AppliedCommand::Assert(_)))
    ));
    assert_eq!(session.assertions().count(), 0);
    assert!(session.query_generation() > generation);
    assert_eq!(
        session.check(&[], CheckLimits::default()).unwrap(),
        memout()
    );

    run(&mut session, "(assert (= x x))").unwrap();
    assert_eq!(session.assertions().count(), 1);
    assert_eq!(
        session.check(&[], CheckLimits::default()).unwrap(),
        memout()
    );
    run(&mut session, "(pop 1)").unwrap();
    assert_eq!(
        session.check(&[], CheckLimits::default()).unwrap(),
        CheckStatus::Sat
    );
}

#[test]
fn the_definition_walk_polls_the_memory_signal_between_calls() {
    // The first sample is clear and later samples report pressure, so the signal rises while the walk runs.
    let mut samples = 0;
    let governor = crate::__runtime::MemoryGovernor::with_pressure_reader(
        crate::__runtime::AccountingScope::ProcessOnly,
        move || {
            samples += 1;
            Ok(samples > 1)
        },
    )
    .unwrap();
    let mut session = Session::try_with_runtime(bit_vector_config(), governor.resources()).unwrap();
    run(&mut session, "(declare-const x (_ BitVec 8))").unwrap();
    run(
        &mut session,
        "(define-fun f0 ((y (_ BitVec 8))) (_ BitVec 8) (bvadd y #x01))",
    )
    .unwrap();
    // Every level applies the one before it to distinct argument terms, so the walk has 2^40 instances to visit.
    for level in 1..=40 {
        let text = format!(
            "(define-fun f{level} ((y (_ BitVec 8))) (_ BitVec 8) (f{previous} (f{previous} y)))",
            previous = level - 1
        );
        run(&mut session, &text).unwrap();
    }
    run(&mut session, "(assert (= (f40 x) x))").unwrap();
    assert_eq!(session.assertions().count(), 0);
    assert_eq!(
        session.check(&[], CheckLimits::default()).unwrap(),
        memout()
    );
}

fn cached_bv_session() -> Session {
    Session::try_with_config(SessionConfig {
        logic: Logic::QfBv,
        proof_mode: ProofMode::Disabled,
    })
    .unwrap()
}

fn bv_command(session: &mut Session, text: &str) {
    execute(session, form(text), CheckLimits::default()).unwrap();
}

fn bv_term(session: &mut Session, text: &str) -> Term {
    crate::elaboration::elaborate(session, form(text))
        .unwrap()
        .term
}

#[test]
fn bv_environment_reuses_assertion_bindings_and_extends_definition_indices() {
    let mut session = cached_bv_session();
    bv_command(&mut session, "(declare-const x (_ BitVec 8))");
    bv_command(
        &mut session,
        "(define-fun first () (_ BitVec 8) (bvxor x #x01))",
    );
    let first = session.bit_vector_environment().unwrap();
    let first_body = Arc::clone(&first.syntax.definitions[0]);
    for _ in 0..3 {
        bv_command(&mut session, "(assert (= first first))");
        assert!(Arc::ptr_eq(
            &first,
            &session.bit_vector_environment().unwrap()
        ));
    }
    bv_command(&mut session, "(declare-const y (_ BitVec 8))");
    bv_command(
        &mut session,
        "(define-fun second () (_ BitVec 8) (bvadd first y))",
    );
    bv_command(
        &mut session,
        "(define-fun third () (_ BitVec 8) (bvsub second first))",
    );
    let extended = session.bit_vector_environment().unwrap();
    assert_eq!(first.definitions.len(), 1);
    assert_eq!(extended.definitions.len(), 3);
    assert!(Arc::ptr_eq(&first_body, &extended.syntax.definitions[0]));
    let actual = bv_term(&mut session, "third");
    let expected = bv_term(
        &mut session,
        "(bvsub (bvadd (bvxor x #x01) y) (bvxor x #x01))",
    );
    assert_eq!(actual, expected);
    assert!(Arc::ptr_eq(
        &extended,
        &session.bit_vector_environment().unwrap()
    ));
}

#[test]
fn bv_environment_initializes_lazy_ancestors_before_child_bindings() {
    let mut session = cached_bv_session();
    bv_command(&mut session, "(declare-const x (_ BitVec 8))");
    session.push(2).unwrap();
    bv_command(&mut session, "(declare-const y (_ BitVec 8))");
    let actual = bv_term(&mut session, "(bvadd x y)");
    let x = session
        .apply(session.lookup_declaration("x").unwrap(), &[])
        .unwrap();
    let y = session
        .apply(session.lookup_declaration("y").unwrap(), &[])
        .unwrap();
    assert_eq!(
        actual,
        session
            .bit_vector_apply(BitVectorOperator::Add, &[x, y])
            .unwrap()
    );
    session.pop(2).unwrap();
    assert_eq!(bv_term(&mut session, "x"), x);
    assert!(crate::elaboration::elaborate(&mut session, form("y")).is_err());
}

#[test]
fn bv_environment_pop_and_sibling_rebinding_retire_declarations_and_definitions() {
    let mut session = cached_bv_session();
    session.push(1).unwrap();
    bv_command(&mut session, "(declare-const x (_ BitVec 8))");
    bv_command(&mut session, "(define-fun f () (_ BitVec 8) (bvnot x))");
    let retired = bv_term(&mut session, "f");
    session.pop(1).unwrap();
    for name in ["x", "f"] {
        assert!(crate::elaboration::elaborate(&mut session, form(name)).is_err());
    }
    session.push(1).unwrap();
    bv_command(&mut session, "(declare-const x (_ BitVec 16))");
    bv_command(&mut session, "(define-fun f () (_ BitVec 16) (bvneg x))");
    let actual = bv_term(&mut session, "f");
    assert_ne!(actual, retired);
    assert_eq!(
        session
            .bit_vector_width(session.term_sort(actual).unwrap())
            .unwrap(),
        Some(16)
    );
    assert_eq!(actual, bv_term(&mut session, "(bvneg x)"));
    session.pop(1).unwrap();
    assert!(crate::elaboration::elaborate(&mut session, form("f")).is_err());
}

#[test]
fn bv_environment_resets_drop_cached_bindings_before_same_spelling_redeclaration() {
    for full_reset in [false, true] {
        let mut session = cached_bv_session();
        bv_command(&mut session, "(declare-const x (_ BitVec 8))");
        bv_command(&mut session, "(define-fun f () (_ BitVec 8) (bvnot x))");
        bv_term(&mut session, "f");
        if full_reset {
            session.reset().unwrap();
            session.set_logic(Logic::QfBv).unwrap();
        } else {
            session.reset_assertions().unwrap();
        }
        for name in ["x", "f"] {
            assert!(crate::elaboration::elaborate(&mut session, form(name)).is_err());
        }
        bv_command(&mut session, "(declare-const x (_ BitVec 16))");
        bv_command(&mut session, "(define-fun f () (_ BitVec 16) (bvneg x))");
        let actual = bv_term(&mut session, "f");
        assert_eq!(actual, bv_term(&mut session, "(bvneg x)"));
        assert_eq!(
            session
                .bit_vector_width(session.term_sort(actual).unwrap())
                .unwrap(),
            Some(16)
        );
    }
}

#[test]
fn bv_environment_rejected_commands_preserve_cached_bindings_and_term_rollback() {
    let mut session = cached_bv_session();
    bv_command(&mut session, "(declare-const x (_ BitVec 8))");
    bv_command(&mut session, "(define-fun f () (_ BitVec 8) x)");
    let cached = session.bit_vector_environment().unwrap();
    for text in [
        "(define-fun bad () Bool (bvadd x #x01))",
        "(assert (! (= #b0 #b0) :named f))",
        "(check-sat-assuming (#b0))",
    ] {
        let before = (
            session.context.bit_vector_checkpoint(),
            session.stats(),
            session.query_generation(),
        );
        assert!(execute(&mut session, form(text), CheckLimits::default()).is_err());
        assert_eq!(
            (
                session.context.bit_vector_checkpoint(),
                session.stats(),
                session.query_generation(),
            ),
            before
        );
        assert!(Arc::ptr_eq(
            &cached,
            &session.bit_vector_environment().unwrap()
        ));
    }
    bv_command(&mut session, "(define-fun bad () (_ BitVec 8) (bvnot f))");
    let actual = bv_term(&mut session, "bad");
    assert_eq!(actual, bv_term(&mut session, "(bvnot x)"));
}

#[test]
fn bv_environment_cache_keeps_session_send_and_sync() {
    fn send_and_sync<T: Send + Sync>() {}
    send_and_sync::<Session>();
}

#[test]
fn bv_environment_rejects_outer_definition_redeclaration_without_hiding_outer_binding() {
    let mut session = cached_bv_session();
    bv_command(&mut session, "(declare-const x (_ BitVec 8))");
    bv_command(&mut session, "(define-fun f () (_ BitVec 8) (bvnot x))");
    let outer = bv_term(&mut session, "f");
    session.push(1).unwrap();
    let before = (session.stats(), session.query_generation());
    assert!(execute(
        &mut session,
        form("(define-fun f () (_ BitVec 8) (bvneg x))"),
        CheckLimits::default(),
    )
    .is_err());
    assert_eq!((session.stats(), session.query_generation()), before);
    assert_eq!(bv_term(&mut session, "f"), outer);
    assert_eq!(bv_term(&mut session, "(bvnot x)"), outer);
    session.pop(1).unwrap();
    assert_eq!(bv_term(&mut session, "f"), outer);
}
