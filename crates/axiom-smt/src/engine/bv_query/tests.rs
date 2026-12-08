use super::*;
use crate::command::{execute, CommandOutcomeKind};
use crate::engine::aig::AigBudget;
use crate::engine::bv_compose::{decide_bv_with_limits, BvOutcome, ComposeLimits};
use crate::query::{CancellationToken, CheckLimits, ProofMode, SessionConfig};
use crate::reader::{ReadOutcome, SExprReader};
use crate::session::Session;

fn session() -> Session {
    Session::try_with_config(SessionConfig {
        logic: Logic::QfBv,
        proof_mode: ProofMode::Disabled,
    })
    .unwrap()
}

fn command(session: &mut Session, text: &str) {
    let mut reader = SExprReader::new("bv-query.smt2");
    reader.feed(text.as_bytes()).unwrap();
    reader.finish();
    let ReadOutcome::Item(form) = reader.next_form().unwrap() else {
        panic!("one command")
    };
    assert!(matches!(
        execute(session, form, CheckLimits::default()).unwrap().kind,
        CommandOutcomeKind::Applied(_)
    ));
}

fn outcome(snapshot: &QuerySnapshot) -> BvOutcome {
    let control = CheckControl::new(&CheckLimits::default());
    let lowered = lower(snapshot, &control).unwrap();
    assert_eq!(lowered.terms.len(), snapshot.term_table().query_len());
    let budget = AigBudget {
        max_vars: 100_000,
        max_clauses: 400_000,
        max_work: 1_000_000,
    };
    decide_bv_with_limits(
        &lowered.problem,
        &budget,
        &ComposeLimits::for_budget(&budget),
        &control,
    )
    .unwrap()
    .0
}

#[test]
fn one_bit_query_lowers_to_the_composed_path() {
    let mut session = session();
    command(&mut session, "(declare-const x (_ BitVec 1))");
    command(&mut session, "(assert (= x #b1))");
    let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
    assert!(matches!(outcome(&snapshot), BvOutcome::Satisfiable(_)));
}

#[test]
fn multi_bit_overflow_and_comparison_keep_original_sort_and_value() {
    let mut session = session();
    command(&mut session, "(assert (bvuaddo #xf #x1))");
    command(&mut session, "(assert (bvult (bvadd #xf #x1) #xf))");
    let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
    let lowered = lower(&snapshot, &CheckControl::new(&CheckLimits::default())).unwrap();
    for node in lowered.problem.nodes() {
        let original = lowered
            .terms
            .iter()
            .find_map(|&(term, id)| (id == node.id).then_some(term))
            .unwrap();
        assert_eq!(snapshot.term(original).unwrap().sort, node.sort);
        assert_eq!(
            snapshot.bit_vector_width(node.sort),
            node.width.map(NonZeroU32::get)
        );
    }
    assert!(matches!(outcome(&snapshot), BvOutcome::Satisfiable(_)));
}

#[test]
fn three_distinct_one_bit_values_remain_unsatisfiable() {
    let mut session = session();
    for name in ["x", "y", "z"] {
        command(
            &mut session,
            &format!("(declare-const {name} (_ BitVec 1))"),
        );
    }
    command(&mut session, "(assert (distinct x y z))");
    let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
    assert_eq!(outcome(&snapshot), BvOutcome::Unsatisfiable);
}

#[test]
fn temporary_negative_assumption_terms_retain_order_polarity_and_repeats() {
    let mut session = session();
    let boolean = session.bool_sort();
    let p = session.declare("p", &[], boolean).unwrap();
    let p = session.apply(p, &[]).unwrap();
    let not_p = session.construct(Operator::Not, &[p]).unwrap();
    let truth = session.construct(Operator::BoolConst(true), &[]).unwrap();
    session.assert(truth, None).unwrap();
    let snapshot = session
        .prepare_query(&[not_p, not_p, p], CheckLimits::default())
        .unwrap();
    let lowered = lower(&snapshot, &CheckControl::new(&CheckLimits::default())).unwrap();
    let originals: Vec<_> = lowered
        .problem
        .roots()
        .iter()
        .map(|root| {
            lowered
                .terms
                .iter()
                .find_map(|&(term, id)| (id == root.node).then_some(term))
                .unwrap()
        })
        .collect();
    assert_eq!(originals, [truth, not_p, not_p, p]);
    assert_eq!(outcome(&snapshot), BvOutcome::Unsatisfiable);
}

#[test]
fn captured_shape_operations_use_the_original_result_sort() {
    let mut session = session();
    command(&mut session, "(declare-const x (_ BitVec 4))");
    let shapes = [
        "(bvcomp x x)",
        "(concat x #b1)",
        "((_ extract 2 1) x)",
        "((_ repeat 2) x)",
        "((_ zero_extend 3) x)",
        "((_ sign_extend 3) x)",
        "((_ rotate_left 9) x)",
        "((_ rotate_right 9) x)",
        "(ite true x #xf)",
    ];
    for shape in shapes {
        command(&mut session, &format!("(assert (= {shape} {shape}))"));
    }
    let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
    assert!(matches!(outcome(&snapshot), BvOutcome::Satisfiable(_)));
}

#[test]
fn wide_literal_lowers_and_decides_with_genuine_guards() {
    let mut session = session();
    let literal = session.bit_vector_literal("1", 5000).unwrap();
    let equality = session
        .construct(Operator::Equal, &[literal, literal])
        .unwrap();
    session.assert(equality, None).unwrap();
    let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
    let lowered = lower(&snapshot, &CheckControl::new(&CheckLimits::default())).unwrap();
    let budget = AigBudget {
        max_vars: 100_000,
        max_clauses: 400_000,
        max_work: 1_000_000,
    };
    assert!(matches!(
        decide_bv_with_limits(
            &lowered.problem,
            &budget,
            &ComposeLimits::for_budget(&budget),
            &CheckControl::new(&CheckLimits::default()),
        )
        .unwrap()
        .0,
        BvOutcome::Satisfiable(_)
    ));
}

#[test]
fn extreme_literal_refuses_via_cancellation_not_the_legacy_cap() {
    let mut session = session();
    let literal = session.bit_vector_literal("1", u32::MAX).unwrap();
    let equality = session
        .construct(Operator::Equal, &[literal, literal])
        .unwrap();
    session.assert(equality, None).unwrap();
    let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
    let cancellation = CancellationToken::new();
    cancellation.cancel();
    let control = CheckControl::new(&CheckLimits {
        cancellation: Some(cancellation),
        ..CheckLimits::default()
    });
    assert!(matches!(
        lower(&snapshot, &control),
        Err(Error::Stopped(StopReason::Cancelled))
    ));
}

#[test]
fn unused_extreme_declaration_lowers_and_decides() {
    let mut session = session();
    let sort = session.bit_vector_sort(u32::MAX).unwrap();
    session.declare("unused", &[], sort).unwrap();
    let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
    let lowered = lower(&snapshot, &CheckControl::new(&CheckLimits::default())).unwrap();
    assert_eq!(lowered.problem.nodes().len(), 0);
}

#[test]
fn public_check_on_unused_extreme_declaration_completes_within_a_short_budget() {
    let mut session = session();
    let sort = session.bit_vector_sort(u32::MAX).unwrap();
    session.declare("unused", &[], sort).unwrap();
    let status = session
        .check(
            &[],
            CheckLimits {
                timeout: Some(std::time::Duration::from_millis(200)),
                cancellation: None,
            },
        )
        .unwrap();
    assert!(
        matches!(
            status,
            crate::session::CheckStatus::Sat
                | crate::session::CheckStatus::Unsat
                | crate::session::CheckStatus::Unknown(_)
        ),
        "controlled outcome on an empty extreme-width query: {status:?}"
    );
}

#[test]
fn public_check_on_wide_widths_keeps_source_and_model_checks_honest() {
    let width = 5000usize;
    let literal_text = format!("#b{}1", "0".repeat(width - 1));

    // Source admission: a wide literal is admitted, the check decides, the
    // SAT candidate commits a validated model, and the public model read-back
    // path still refuses values above the unchanged model width cap.
    {
        let mut session = session();
        command(
            &mut session,
            &format!("(declare-const x (_ BitVec {width}))"),
        );
        command(&mut session, &format!("(assert (= x {literal_text}))"));
        let status = session
            .check(&[], CheckLimits::default())
            .expect("check must not fail");
        assert_eq!(
            status,
            crate::session::CheckStatus::Sat,
            "wide SAT is decided and published"
        );
        assert!(
            session.current_model_handle().is_some(),
            "SAT commits a model"
        );
    }

    // Public model read-back: the value's sort admits wide widths in the
    // model cert, but the content-free read-back path still enforces the
    // unchanged model cap and refuses honestly.
    {
        let mut session = session();
        let sort = session.bit_vector_sort(width as u32).unwrap();
        let declaration = session.declare("x", &[], sort).unwrap();
        let x = session.apply(declaration, &[]).unwrap();
        let literal = session.bit_vector_literal("1", width as u32).unwrap();
        let equality = session.construct(Operator::Equal, &[x, literal]).unwrap();
        session.assert(equality, None).unwrap();
        assert_eq!(
            session.check(&[], CheckLimits::default()).unwrap(),
            crate::session::CheckStatus::Sat
        );
        let handle = session.current_model_handle().expect("SAT commits a model");
        let error = session.get_value(handle, x).unwrap_err();
        assert!(
            matches!(error, crate::session::ModelAccessError::InvalidValueTerm),
            "the unchanged model read-back cap still refuses wide values: {error:?}"
        );
    }

    // UNSAT candidate: x equal to the literal and x distinct from it.
    {
        let mut session = session();
        command(
            &mut session,
            &format!("(declare-const x (_ BitVec {width}))"),
        );
        command(&mut session, &format!("(assert (= x {literal_text}))"));
        command(
            &mut session,
            &format!("(assert (distinct x {literal_text}))"),
        );
        let status = session
            .check(&[], CheckLimits::default())
            .expect("check must not fail");
        assert_eq!(
            status,
            crate::session::CheckStatus::Unsat,
            "wide UNSAT is decided without a model"
        );
    }
}

#[test]
fn cancellation_stops_lowering_and_fresh_control_recovers() {
    let mut session = session();
    command(&mut session, "(assert (= #x1 #x1))");
    let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
    let cancellation = CancellationToken::new();
    cancellation.cancel();
    let control = CheckControl::new(&CheckLimits {
        cancellation: Some(cancellation),
        ..CheckLimits::default()
    });
    assert!(matches!(lower(&snapshot, &control), Err(Error::Stopped(_))));
    assert!(matches!(outcome(&snapshot), BvOutcome::Satisfiable(_)));
}

#[test]
fn captured_query_above_the_old_term_cap_lowers_without_a_shape_refusal() {
    let mut session = session();
    let boolean = session.bool_sort();
    let declaration = session.declare("p", &[], boolean).unwrap();
    let mut term = session.apply(declaration, &[]).unwrap();
    for _ in 0..100_001 {
        term = session.construct(Operator::Not, &[term]).unwrap();
    }
    session.assert(term, None).unwrap();
    let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
    assert!(snapshot.term_table().query_len() > 100_000);
    let lowered = lower(&snapshot, &CheckControl::new(&CheckLimits::default())).unwrap();
    assert_eq!(lowered.terms.len(), snapshot.term_table().query_len());
    assert_eq!(lowered.problem.roots().len(), 1);
}

#[test]
fn query_allocation_failure_is_a_memory_stop_and_keeps_stop_priority() {
    let mut values = Vec::<(Term, IrId)>::new();
    let control = CheckControl::new(&CheckLimits::default());
    assert_eq!(
        reserve(&mut values, usize::MAX, &control),
        Err(Error::Stopped(StopReason::ResourceExhausted(
            ResourceKind::Memory
        )))
    );
    assert!(values.is_empty());
    assert_eq!(
        control.poll(),
        Err(StopReason::ResourceExhausted(ResourceKind::Memory))
    );
    let cancellation = CancellationToken::new();
    cancellation.cancel();
    let control = CheckControl::new(&CheckLimits {
        cancellation: Some(cancellation),
        ..CheckLimits::default()
    });
    assert_eq!(
        reserve(&mut values, usize::MAX, &control),
        Err(Error::Stopped(StopReason::Cancelled))
    );
    assert!(values.is_empty());
}

#[test]
fn query_ir_capacity_is_a_resource_stop_without_relabeling_invalid_input() {
    for error in [
        Error::Invalid(Invalid::Ir(IrError::IdExhausted)),
        Error::Invalid(Invalid::Bv(BvError::Ir(IrError::IdExhausted))),
        Error::Invalid(Invalid::IdentitySpace),
    ] {
        let control = CheckControl::new(&CheckLimits::default());
        assert_eq!(
            resource_error(error, &control),
            Error::Stopped(StopReason::ResourceExhausted(
                ResourceKind::IdentityCapacity
            ))
        );
        assert_eq!(
            control.poll(),
            Err(StopReason::ResourceExhausted(
                ResourceKind::IdentityCapacity
            ))
        );
    }
    let control = CheckControl::new(&CheckLimits::default());
    assert_eq!(
        resource_error(Error::Invalid(Invalid::DescriptorMismatch), &control),
        Error::Invalid(Invalid::DescriptorMismatch)
    );
    assert_eq!(control.poll(), Ok(()));
}

/// The binding check of the private QF_UFBV lowering.
pub(super) mod binding {
    use super::super::private::{check_binding, lower_private, BindingError, PrivateQuery};
    use super::super::{lower, Error};
    use crate::check_control::CheckControl;
    use crate::command::execute;
    use crate::engine::ir::IrId;
    use crate::query::QuerySnapshot;
    use crate::query::{CheckLimits, Logic, ProofMode, SessionConfig};
    use crate::reader::{ReadOutcome, SExprReader};
    use crate::session::Session;
    use crate::term::{Declaration, Operator, SortDescriptor};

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

    fn lowered(script: &str) -> (QuerySnapshot, PrivateQuery, CheckControl) {
        let mut session = session(script);
        let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
        let control = CheckControl::new(&CheckLimits::default());
        let query = lower_private(&snapshot, &control).unwrap();
        (snapshot, query, control)
    }

    /// The captured index of the first application of `name`.
    fn application(snapshot: &QuerySnapshot, name: &str) -> usize {
        let table = snapshot.term_table();
        (0..table.query_len())
            .find(|&index| {
                matches!(table.node(index as u32).operator, Operator::Apply(declaration)
                if snapshot.declaration(declaration).unwrap().name == name)
            })
            .unwrap()
    }

    fn private(query: &PrivateQuery, snapshot: &QuerySnapshot, name: &str) -> Declaration {
        query
            .declarations
            .iter()
            .find(|(captured, _)| snapshot.declaration(*captured).unwrap().name == name)
            .unwrap()
            .1
    }

    fn bound(snapshot: &QuerySnapshot, query: &mut PrivateQuery, control: &CheckControl) {
        assert_eq!(check_binding(snapshot, query, control), Ok(()));
    }

    use crate::term::BitVectorOperator as P;

    thread_local! {
        static LOWERING_OPERATOR: std::cell::Cell<Option<(P, P)>> = const { std::cell::Cell::new(None) };
    }

    pub(in crate::engine::bv_query) fn lowering_operator(operation: P) -> P {
        match LOWERING_OPERATOR.get() {
            Some((original, replacement)) if operation == original => replacement,
            _ => operation,
        }
    }

    fn plant_operator(original: P, replacement: P) {
        LOWERING_OPERATOR.set(Some((original, replacement)));
    }

    #[derive(Clone, Copy)]
    enum ApplicationFault {
        FunctionArguments,
        StoreArguments,
        SelectIndex(Option<IrId>),
    }

    thread_local! {
        static LOWERING_APPLICATION: std::cell::Cell<Option<ApplicationFault>> = const { std::cell::Cell::new(None) };
    }

    pub(in crate::engine::bv_query) fn lowering_arguments(arguments: &mut [IrId]) {
        match (LOWERING_APPLICATION.get(), arguments.len()) {
            (Some(ApplicationFault::FunctionArguments), 2) => {
                arguments.swap(0, 1);
                LOWERING_APPLICATION.set(None);
            }
            (Some(ApplicationFault::StoreArguments), 3) => {
                arguments.swap(1, 2);
                LOWERING_APPLICATION.set(None);
            }
            (Some(ApplicationFault::SelectIndex(None)), 3) => {
                LOWERING_APPLICATION.set(Some(ApplicationFault::SelectIndex(Some(arguments[2]))));
            }
            (Some(ApplicationFault::SelectIndex(Some(index))), 2) => {
                arguments[1] = index;
                LOWERING_APPLICATION.set(None);
            }
            _ => {}
        }
    }

    #[test]
    fn private_application_lowering_faults_refuse_publication() {
        use crate::session::{CheckStatus, UnknownReason};
        for (fault, logic, script) in [
            (
                ApplicationFault::FunctionArguments,
                Logic::QfUfBv,
                "(declare-fun f ((_ BitVec 4) (_ BitVec 4)) (_ BitVec 4))
              (assert (= (f #x1 #x2) #x1))(assert (distinct (f #x2 #x1) #x1))",
            ),
            (
                ApplicationFault::StoreArguments,
                Logic::QfAbv,
                "(declare-const a (Array (_ BitVec 4) (_ BitVec 4)))
              (assert (= (select (store a #x1 #x2) #x1) #x2))(assert (= (select a #x1) #x0))",
            ),
            (
                ApplicationFault::SelectIndex(None),
                Logic::QfAufbv,
                "(declare-const a (Array (_ BitVec 4) (_ BitVec 4)))
              (assert (= (select (store a #x1 #x2) #x1) #x2))(assert (= (select a #x2) #x0))",
            ),
        ] {
            let mut session = Session::try_with_config(SessionConfig {
                logic,
                proof_mode: ProofMode::Disabled,
            })
            .unwrap();
            let mut reader = SExprReader::new("private-applications.smt2");
            reader.feed(script.as_bytes()).unwrap();
            reader.finish();
            while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
                execute(&mut session, form, CheckLimits::default()).unwrap();
            }
            LOWERING_APPLICATION.set(Some(fault));
            assert_eq!(
                session.check(&[], CheckLimits::default()).unwrap(),
                CheckStatus::Unknown(UnknownReason::CertificateRejected)
            );
            assert_eq!(
                session.check(&[], CheckLimits::default()).unwrap(),
                CheckStatus::Sat
            );
        }
    }

    #[test]
    fn private_operator_tables_refuse_kinds_without_a_captured_operator() {
        use crate::engine::bv_binding::matches_operator;
        use crate::engine::ir::{BvKind, IrKind};
        for kind in [IrKind::Bound(0), IrKind::BitVector(BvKind::BitSelect(0))] {
            assert!(!matches_operator(P::Add, kind));
        }
    }

    #[test]
    fn private_concat_child_order_is_bound() {
        use crate::engine::ir::{BvKind, IrKind};
        let (snapshot, mut query, control) = lowered(
            "(declare-const x (_ BitVec 4))(declare-const y (_ BitVec 4))
             (assert (= (concat x y) #x12))",
        );
        bound(&snapshot, &mut query, &control);
        let index = query
            .terms
            .iter()
            .position(|&(_, id)| {
                query.arena.view(id).unwrap().kind == IrKind::BitVector(BvKind::Concat)
            })
            .unwrap();
        let view = query.arena.view(query.terms[index].1).unwrap();
        let sort = view.sort;
        let mut arguments: Vec<_> = view.arguments().collect();
        arguments.reverse();
        query.terms[index].1 = query
            .arena
            .intern_bv_captured_shape(BvKind::Concat, sort, &arguments)
            .unwrap();
        assert_eq!(
            check_binding(&snapshot, &mut query, &control),
            Err(BindingError::Node(index as u32))
        );
    }

    #[test]
    fn private_operator_lowering_faults_refuse_publication() {
        use crate::session::{CheckStatus, UnknownReason};
        for (original, replacement, assertion) in [
            (P::Add, P::Subtract, "(= (bvadd #x1 #x1) #x2)"),
            (P::AndBits, P::OrBits, "(= (bvand #x1 #x2) #x0)"),
            (P::Shl, P::Lshr, "(= (bvshl #x1 #x1) #x2)"),
            (P::Ult, P::Ule, "(not (bvult #x1 #x1))"),
            (
                P::Extract(2, 1),
                P::Extract(3, 2),
                "(= ((_ extract 2 1) #x2) #b01)",
            ),
            (
                P::Repeat(2),
                P::ZeroExtend(2),
                "(= ((_ repeat 2) #b10) #b1010)",
            ),
            (
                P::ZeroExtend(2),
                P::SignExtend(2),
                "(= ((_ zero_extend 2) #b10) #b0010)",
            ),
            (
                P::RotateLeft(1),
                P::RotateRight(1),
                "(= ((_ rotate_left 1) #x1) #x2)",
            ),
            (P::Udiv, P::Urem, "(= (bvudiv #x6 #x2) #x3)"),
            (P::Uaddo, P::Saddo, "(not (bvuaddo #x7 #x1))"),
        ] {
            let script = format!("(declare-fun f ((_ BitVec 4)) (_ BitVec 4))(assert {assertion})");
            let mut session = session(&script);
            let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
            let control = CheckControl::new(&CheckLimits::default());
            plant_operator(original, replacement);
            let mut query = lower_private(&snapshot, &control).unwrap();
            assert!(
                matches!(
                    check_binding(&snapshot, &mut query, &control),
                    Err(BindingError::Node(_))
                ),
                "{assertion}"
            );
            plant_operator(original, replacement);
            assert_eq!(
                session.check(&[], CheckLimits::default()).unwrap(),
                CheckStatus::Unknown(UnknownReason::CertificateRejected),
                "{assertion}"
            );
            LOWERING_OPERATOR.set(None);
            assert_eq!(
                session.check(&[], CheckLimits::default()).unwrap(),
                CheckStatus::Sat,
                "{assertion}"
            );
        }
    }

    #[test]
    fn isolated_private_core_resolve_refuses_a_lowering_fault() {
        use crate::engine::encode::EngineStats;
        use crate::engine::unsat_core::selfcheck::{resolve_subset, IsolatedAnswer};
        let source = "(set-logic QF_UFBV)(declare-fun f ((_ BitVec 2)) (_ BitVec 2))
            (declare-const x (_ BitVec 2))(assert (! (= x #b01) :named a))
            (assert (! (= (bvadd x #b01) #b10) :named b))(check-sat)";
        let mut original = session(
            &source
                .replace("(set-logic QF_UFBV)", "")
                .replace("(check-sat)", ""),
        );
        let snapshot = original.prepare_query(&[], CheckLimits::default()).unwrap();
        let names: Vec<_> = snapshot
            .assertions()
            .iter()
            .map(|assertion| assertion.id)
            .collect();
        let control = CheckControl::new(&CheckLimits::default());
        plant_operator(P::Add, P::Subtract);
        assert_eq!(
            resolve_subset(
                source,
                &snapshot,
                &names,
                &control,
                &mut EngineStats::default()
            ),
            IsolatedAnswer::Unknown
        );
        LOWERING_OPERATOR.set(None);
        assert_eq!(
            resolve_subset(
                source,
                &snapshot,
                &names,
                &control,
                &mut EngineStats::default()
            ),
            IsolatedAnswer::Sat
        );
    }

    #[test]
    fn private_arena_width_must_match_the_context_descriptor() {
        use crate::engine::ir::IrArena;
        let (snapshot, mut query, control) =
            lowered("(declare-const x (_ BitVec 4))(assert (= x #x1))");
        let index = application(&snapshot, "x");
        assert_eq!(index, 0);
        let declaration = private(&query, &snapshot, "x");
        let sort = query.arena.view(query.terms[index].1).unwrap().sort;
        let mut arena = IrArena::try_new(query.context.bool_sort()).unwrap();
        arena
            .register_captured_bv_sort(sort, std::num::NonZeroU32::new(3).unwrap())
            .unwrap();
        query.terms[index].1 = arena
            .intern_application(declaration, &[], sort, &[])
            .unwrap();
        query.arena = arena;
        assert_eq!(
            check_binding(&snapshot, &mut query, &control),
            Err(BindingError::Node(0))
        );
    }

    #[test]
    fn private_array_roles_and_ordered_store_children_are_bound() {
        use super::super::private::{check_binding_arrays, lower_private_arrays};
        let mut session = Session::try_with_config(SessionConfig {
            logic: Logic::QfAufbv,
            proof_mode: ProofMode::Disabled,
        })
        .unwrap();
        super::command(
            &mut session,
            "(declare-const a (Array (_ BitVec 4) (_ BitVec 4)))",
        );
        super::command(
            &mut session,
            "(assert (= (select (store a #x1 #x2) #x1) #x2))",
        );
        let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
        let roles = session.captured_arrays(&snapshot);
        let control = CheckControl::new(&CheckLimits::default());
        let mut query = lower_private_arrays(&snapshot, &roles, &control).unwrap();
        assert_eq!(
            check_binding_arrays(&snapshot, &roles, &mut query, &control),
            Ok(())
        );
        let role = query.arrays[0].1;
        query.arrays[0].1.select = role.store;
        assert_eq!(
            check_binding_arrays(&snapshot, &roles, &mut query, &control),
            Err(BindingError::Declarations)
        );
        query.arrays[0].1 = role;
        let index = query.terms.iter().position(|&(_, id)| matches!(query.arena.view(id).unwrap().kind, crate::engine::ir::IrKind::Ground(Operator::Apply(declaration)) if declaration == role.store)).unwrap();
        let view = query.arena.view(query.terms[index].1).unwrap();
        let mut children: Vec<_> = view.arguments().collect();
        children.swap(1, 2);
        query.terms[index].1 = query
            .arena
            .intern_application(
                role.store,
                &[role.sort, role.index, role.element],
                role.sort,
                &children,
            )
            .unwrap();
        assert_eq!(
            check_binding_arrays(&snapshot, &roles, &mut query, &control),
            Err(BindingError::Node(index as u32))
        );
    }

    const SCALAR_DECLARATIONS: &str = "(declare-fun x () (_ BitVec 8))(declare-fun y () (_ BitVec 8))\
        (declare-fun z () (_ BitVec 8))(declare-fun w () (_ BitVec 16))(declare-fun b () Bool)(declare-fun c () Bool)";

    /// Scripts over `SCALAR_DECLARATIONS` that use every captured operator, both Boolean connectives and bit-vector operators.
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

    #[test]
    fn every_private_operator_binds_through_independent_tables() {
        for script in FAITHFUL {
            let (snapshot, mut query, control) = lowered(&format!(
                "{SCALAR_DECLARATIONS}(declare-fun f ((_ BitVec 8)) (_ BitVec 8)){script}"
            ));
            bound(&snapshot, &mut query, &control);
        }
    }

    const TWO_FUNCTIONS: &str = "(declare-fun f ((_ BitVec 4)) (_ BitVec 4))
    (declare-fun h ((_ BitVec 4)) (_ BitVec 4))(declare-const x (_ BitVec 4))
    (assert (distinct (f x) (h x)))";

    #[test]
    fn an_application_lowered_to_another_function_is_refused() {
        let (snapshot, mut query, control) = lowered(TWO_FUNCTIONS);
        bound(&snapshot, &mut query, &control);
        let index = application(&snapshot, "f");
        let h = private(&query, &snapshot, "h");
        let id = query.terms[index].1;
        let view = query.arena.view(id).unwrap();
        let (sort, arguments): (_, Vec<_>) = (view.sort, view.arguments().collect());
        let argument_sorts: Vec<_> = arguments
            .iter()
            .map(|&argument| query.arena.view(argument).unwrap().sort)
            .collect();
        query.terms[index].1 = query
            .arena
            .intern_application(h, &argument_sorts, sort, &arguments)
            .unwrap();
        assert_eq!(
            check_binding(&snapshot, &mut query, &control),
            Err(BindingError::Node(index as u32))
        );
    }

    #[test]
    fn swapped_or_merged_declaration_images_are_refused() {
        let (snapshot, mut query, control) = lowered(TWO_FUNCTIONS);
        let f = query
            .declarations
            .iter()
            .position(|(captured, _)| snapshot.declaration(*captured).unwrap().name == "f")
            .unwrap();
        let h = query
            .declarations
            .iter()
            .position(|(captured, _)| snapshot.declaration(*captured).unwrap().name == "h")
            .unwrap();
        let (f_image, h_image) = (query.declarations[f].1, query.declarations[h].1);
        query.declarations[f].1 = h_image;
        query.declarations[h].1 = f_image;
        assert_eq!(
            check_binding(&snapshot, &mut query, &control),
            Err(BindingError::Declarations)
        );
        query.declarations[f].1 = f_image;
        query.declarations[h].1 = f_image;
        assert_eq!(
            check_binding(&snapshot, &mut query, &control),
            Err(BindingError::Declarations)
        );
    }

    #[test]
    fn a_permuted_child_slot_is_refused() {
        let (snapshot, mut query, control) = lowered(
            "(declare-fun f ((_ BitVec 4) (_ BitVec 4)) (_ BitVec 4))
        (declare-const x (_ BitVec 4))(declare-const y (_ BitVec 4))
        (assert (distinct (f x y) (f y x)))",
        );
        bound(&snapshot, &mut query, &control);
        let index = application(&snapshot, "f");
        let id = query.terms[index].1;
        let view = query.arena.view(id).unwrap();
        let sort = view.sort;
        let mut arguments: Vec<_> = view.arguments().collect();
        arguments.reverse();
        let argument_sorts: Vec<_> = arguments
            .iter()
            .map(|&argument| query.arena.view(argument).unwrap().sort)
            .collect();
        let f = private(&query, &snapshot, "f");
        query.terms[index].1 = query
            .arena
            .intern_application(f, &argument_sorts, sort, &arguments)
            .unwrap();
        assert_eq!(
            check_binding(&snapshot, &mut query, &control),
            Err(BindingError::Node(index as u32))
        );
    }

    #[test]
    fn a_node_of_another_width_is_refused() {
        let (snapshot, mut query, control) = lowered(
            "(declare-fun f ((_ BitVec 2)) Bool)(declare-const a (_ BitVec 2))
        (declare-const b (_ BitVec 2))(declare-const c (_ BitVec 2))
        (assert (distinct a b c))(assert (f a))",
        );
        bound(&snapshot, &mut query, &control);
        let index = application(&snapshot, "a");
        let wide = query.context.bit_vector_sort(3).unwrap();
        query
            .arena
            .register_captured_bv_sort(wide, std::num::NonZeroU32::new(3).unwrap())
            .unwrap();
        let a = query.context.declare("a", &[], wide).unwrap();
        query.terms[index].1 = query.arena.intern_application(a, &[], wide, &[]).unwrap();
        assert_eq!(
            check_binding(&snapshot, &mut query, &control),
            Err(BindingError::Node(index as u32))
        );
    }

    #[test]
    fn reordered_roots_are_refused() {
        let (snapshot, mut query, control) = lowered(
            "(declare-fun f ((_ BitVec 4)) Bool)(declare-const x (_ BitVec 4))
        (assert (f x))(assert (= x #x1))",
        );
        bound(&snapshot, &mut query, &control);
        query.roots.reverse();
        assert_eq!(
            check_binding(&snapshot, &mut query, &control),
            Err(BindingError::Roots)
        );
    }

    #[test]
    fn uninterpreted_sorts_are_refused_before_translation() {
        let mut sorted = session("(declare-sort U 0)(declare-fun f ((_ BitVec 1)) (_ BitVec 1))");
        let snapshot = sorted.prepare_query(&[], CheckLimits::default()).unwrap();
        let sort = snapshot.live_sorts().next().unwrap().0;
        assert!(matches!(
            snapshot.sort_descriptor(sort),
            Some(SortDescriptor::Uninterpreted(_))
        ));
        let control = CheckControl::new(&CheckLimits::default());
        assert!(matches!(
            lower_private(&snapshot, &control),
            Err(Error::Unsupported(_))
        ));
        assert!(matches!(
            lower(&snapshot, &control),
            Err(Error::Unsupported(_))
        ));
    }
}
