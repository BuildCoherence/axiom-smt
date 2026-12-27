use crate::command::{execute, CommandOutcomeKind, CommandRequest};
use crate::elaboration::elaborate;
use crate::query::{CheckLimits, Logic, ProofMode, SessionConfig};
use crate::reader::{ReadOutcome, SExpr, SExprReader};
use crate::session::{CheckStatus, Session};

fn forms(text: &str) -> Vec<SExpr> {
    let mut reader = SExprReader::new("substitution.smt2");
    reader.feed(text.as_bytes()).unwrap();
    reader.finish();
    let mut forms = Vec::new();
    while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
        forms.push(form);
    }
    forms
}

fn session() -> Session {
    Session::try_with_config(SessionConfig {
        logic: Logic::QfBv,
        proof_mode: ProofMode::Disabled,
    })
    .unwrap()
}

fn run(session: &mut Session, text: &str) -> Vec<CheckStatus> {
    let mut statuses = Vec::new();
    for form in forms(text) {
        match execute(session, form, CheckLimits::default()).unwrap().kind {
            CommandOutcomeKind::Request(CommandRequest::Check(prepared)) => {
                statuses.push(session.check_prepared(prepared).unwrap());
            }
            CommandOutcomeKind::Request(CommandRequest::SetLogic(logic)) => {
                session.set_logic(logic).unwrap();
            }
            CommandOutcomeKind::Applied(_) => {}
            other => panic!("unexpected request: {other:?}"),
        }
    }
    statuses
}

fn value(session: &mut Session, name: &str) -> String {
    let term = elaborate(session, forms(name).pop().unwrap()).unwrap().term;
    let handle = session.current_model_handle().unwrap();
    let value = session.get_value(handle, term).unwrap();
    session.serialize_value(handle, value).unwrap()
}

fn products(width: u32) -> String {
    format!(
        "(declare-const a (_ BitVec {width}))
        (declare-const b (_ BitVec {width}))
        (declare-const c (_ BitVec {width}))
        (declare-const x (_ BitVec {width}))
        (declare-const y (_ BitVec {width}))
        (declare-const p (_ BitVec {width}))
        (declare-const q (_ BitVec {width}))
        (assert (= x (bvmul a b)))
        (assert (= (bvmul b c) y))
        (assert (= p (bvmul c x)))
        (assert (= (bvmul a y) q))"
    )
}

#[test]
fn shared_divisor_guess_preserves_values_and_cannot_refute_another_divisor() {
    for (width, divisor) in [(8, "((_ zero_extend 8) d)"), (16, "d")] {
        let mut session = session();
        let mut script = format!("(declare-const d (_ BitVec {width}))(declare-const x (_ BitVec 16))(assert (= x #x0000))");
        for i in 1..=20 {
            script.push_str(&format!(
                "(declare-const q{i} (_ BitVec 16))
                 (assert (= q{i} (bvudiv (bvadd x (_ bv{i} 16)) {divisor})))"
            ));
        }
        script.push_str("(push 1)(assert (= q4 #x0002))(check-sat)");
        assert_eq!(run(&mut session, &script), [CheckStatus::Sat]);
        assert_eq!(value(&mut session, "d"), format!("#b{:0width$b}", 2));
        assert_eq!(value(&mut session, "q17"), "#b0000000000001000");
        assert_eq!(
            run(&mut session, "(pop 1)(assert (= q6 #x0002))(check-sat)"),
            [CheckStatus::Sat]
        );
        assert_eq!(value(&mut session, "d"), format!("#b{:0width$b}", 3));
        assert_eq!(value(&mut session, "q17"), "#b0000000000000101");
        assert_eq!(
            run(&mut session, "(assert (= q4 #x0002))(check-sat)"),
            [CheckStatus::Unsat]
        );
    }
}

#[test]
fn definitions_expose_nested_product_equalities_on_the_public_route() {
    for width in [1, 4, 65] {
        let mut session = session();
        assert_eq!(
            run(
                &mut session,
                &format!("{} (assert (not (= p q))) (check-sat)", products(width))
            ),
            [CheckStatus::Unsat],
            "width {width}"
        );
    }
}

#[test]
fn sat_lift_restores_constants_chains_shared_products_and_both_orientations() {
    for (width, left, right, product, doubled) in
        [(1, 1, 1, 1, 0), (4, 3, 2, 6, 12), (65, 3, 2, 6, 12)]
    {
        let mut session = session();
        let script = format!(
            "(declare-const a (_ BitVec {width}))
            (declare-const x (_ BitVec {width}))
            (declare-const y (_ BitVec {width}))
            (declare-const z (_ BitVec {width}))
            (declare-const shared (_ BitVec {width}))
            (assert (= (_ bv{left} {width}) x))
            (assert (= y x))
            (assert (= z (bvmul y a)))
            (assert (= (bvmul a y) z))
            (assert (= shared (bvadd z z)))
            (assert (= a (_ bv{right} {width})))
            (check-sat)"
        );
        assert_eq!(run(&mut session, &script), [CheckStatus::Sat]);
        for (name, expected) in [("x", left), ("y", left), ("a", right), ("z", product)] {
            assert_eq!(
                value(&mut session, name),
                format!("#b{expected:0width$b}", width = width as usize),
                "{name}, width {width}"
            );
        }
        assert_eq!(
            value(&mut session, "shared"),
            format!("#b{doubled:0width$b}", width = width as usize)
        );
    }
}

#[test]
fn a_lifted_definition_evaluates_its_unconstrained_surviving_variable() {
    let mut session = session();
    assert_eq!(
        run(
            &mut session,
            "(declare-const a (_ BitVec 4)) (declare-const b (_ BitVec 4))
         (declare-const x (_ BitVec 4))
         (assert (= x (bvadd a #x1)))
         (assert (= (bvmul a b) (bvmul b a))) (check-sat)"
        ),
        [CheckStatus::Sat]
    );
    let a = u32::from_str_radix(&value(&mut session, "a")[2..], 2).unwrap();
    let x = u32::from_str_radix(&value(&mut session, "x")[2..], 2).unwrap();
    assert_eq!(x, (a + 1) & 15);
}

#[test]
fn scoped_definitions_and_assumptions_do_not_survive_their_check() {
    let mut session = session();
    let script = format!(
        "{} (declare-const selected Bool)
        (assert (=> selected (not (= p q))))
        (push 1) (assert (= a #x0)) (check-sat)
        (pop 1) (assert (not (= a #x0))) (check-sat)
        (check-sat-assuming (selected))
        (check-sat-assuming ((not selected))) (check-sat)",
        products(4)
    );
    assert_eq!(
        run(&mut session, &script),
        [
            CheckStatus::Sat,
            CheckStatus::Sat,
            CheckStatus::Unsat,
            CheckStatus::Sat,
            CheckStatus::Sat,
        ]
    );
}

#[test]
fn nonroot_equalities_and_cyclic_definitions_keep_their_sat_models() {
    for assertions in [
        "(assert (not (= x #x0)))",
        "(assert (ite condition (= x #x0) (= x #x1))) (assert (= x #x1))",
        "(assert (or (= x #x0) (= y #x0))) (assert (= x #x1))",
        "(assert (= x y)) (assert (= y x)) (assert (not (= x #x0)))",
        "(assert (= x (bvadd y #x1))) (assert (= y (bvsub x #x1)))",
        "(assert (= x (bvmul x x)))",
    ] {
        let mut session = session();
        let script = format!(
            "(declare-const x (_ BitVec 4)) (declare-const y (_ BitVec 4))
            (declare-const condition Bool)
            (assert (= (bvmul x y) (bvmul y x)))
            {assertions} (check-sat)"
        );
        assert_eq!(
            run(&mut session, &script),
            [CheckStatus::Sat],
            "{assertions}"
        );
    }
}

#[test]
fn named_core_replays_its_subset_without_an_unused_definition() {
    use crate::check_control::CheckControl;
    use crate::engine::encode::EngineStats;
    use crate::engine::unsat_core::selfcheck::{resolve_subset, IsolatedAnswer};

    let source = "(set-logic QF_BV)
        (declare-const a (_ BitVec 4)) (declare-const b (_ BitVec 4))
        (declare-const x (_ BitVec 4))
        (assert (! (= x (bvmul a b)) :named definition))
        (assert (! (= x (bvmul b a)) :named product))
        (assert (! (= a #x0) :named zero))
        (assert (! (not (= a #x0)) :named nonzero))";
    let mut full = session();
    full.set_produce_unsat_cores(true).unwrap();
    assert!(run(&mut full, source).is_empty());
    let prepared = full
        .prepare_controlled_query(&[], CheckLimits::default())
        .unwrap();
    let query = prepared.snapshot().unwrap().clone();
    assert_eq!(full.check_prepared(prepared).unwrap(), CheckStatus::Unsat);
    let control = CheckControl::new(&CheckLimits::default());
    let mut kept: Vec<_> = query
        .assertions()
        .iter()
        .filter(|assertion| assertion.original_name.is_some())
        .map(|assertion| assertion.id)
        .collect();
    let mut at = 0;
    while at < kept.len() {
        let mut trial = kept.clone();
        trial.remove(at);
        match resolve_subset(
            source,
            &query,
            &trial,
            &control,
            &mut EngineStats::default(),
        ) {
            IsolatedAnswer::Unsat => kept = trial,
            IsolatedAnswer::Sat => at += 1,
            other => panic!("core probe did not decide: {other:?}"),
        }
    }
    let core: Vec<_> = query
        .assertions()
        .iter()
        .filter(|assertion| kept.contains(&assertion.id))
        .map(|assertion| assertion.original_name.clone().unwrap())
        .collect();
    let expected = vec!["zero".to_owned(), "nonzero".to_owned()];
    assert_eq!(core, expected);
    #[cfg(feature = "certify")]
    assert_eq!(
        full.checked_named_core(&query, source, CheckLimits::default()),
        Ok(expected)
    );
    assert_eq!(
        resolve_subset(source, &query, &kept, &control, &mut EngineStats::default()),
        IsolatedAnswer::Unsat
    );
}

#[test]
fn private_integer_proposal_lifts_the_original_bit_vector_values() {
    let mut session = session();
    assert!(run(
        &mut session,
        "(declare-const a (_ BitVec 4)) (declare-const x (_ BitVec 4))
        (assert (= x (bvmul a #x3)))
        (assert (= x (bvmul #x3 a))) (assert (= a #x2))"
    )
    .is_empty());
    let x = elaborate(&mut session, forms("x").pop().unwrap())
        .unwrap()
        .term;
    let prepared = session
        .prepare_controlled_query(&[], CheckLimits::default())
        .unwrap();
    let model = Session::propose_integer_model(prepared).unwrap().unwrap();
    assert_eq!(
        model
            .bit_vector_text(model.value(x).unwrap())
            .unwrap()
            .unwrap(),
        "#b0110"
    );
    assert!(session.current_model_handle().is_none());
    assert_eq!(
        session.check(&[], CheckLimits::default()).unwrap(),
        CheckStatus::Sat
    );
    assert_eq!(value(&mut session, "x"), "#b0110");
}

#[test]
fn product_free_definitions_restore_wide_add_shift_and_concat_models() {
    for width in [4, 65] {
        let mut session = session();
        let script = format!(
            "(declare-const a (_ BitVec {width}))
            (declare-const x (_ BitVec {width}))
            (declare-const y (_ BitVec {width}))
            (declare-const z (_ BitVec {width}))
            (assert (= (_ bv3 {width}) a))
            (assert (= x (bvadd a (_ bv1 {width}))))
            (assert (= (bvshl x (_ bv1 {width})) y))
            (assert (= z ((_ extract {high} 0) (concat y x))))
            (check-sat)",
            high = width - 1
        );
        assert_eq!(run(&mut session, &script), [CheckStatus::Sat]);
        for (name, expected) in [("a", 3), ("x", 4), ("y", 8), ("z", 4)] {
            assert_eq!(
                value(&mut session, name),
                format!("#b{expected:0width$b}", width = width as usize)
            );
        }
        assert_eq!(
            run(
                &mut session,
                &format!("(assert (= z (_ bv5 {width}))) (check-sat)")
            ),
            [CheckStatus::Unsat]
        );
    }
}

#[test]
fn thousands_of_product_free_definitions_preserve_the_public_answer() {
    let count = 10_000;
    let mut script = String::from("(declare-const x0 (_ BitVec 32)) (assert (= x0 #x00000003))");
    for index in 1..=count {
        script.push_str(&format!(
            "(declare-const x{index} (_ BitVec 32)) (assert (= x{index} (bvadd x{} #x00000001)))",
            index - 1
        ));
    }
    script.push_str("(check-sat)");
    let mut session = session();
    assert_eq!(run(&mut session, &script), [CheckStatus::Sat]);
    assert_eq!(
        value(&mut session, "x10000"),
        "#b00000000000000000010011100010011"
    );
}

#[test]
fn nested_additive_cancellation_preserves_unconstrained_original_values() {
    for width in [4, 65] {
        for negative in [
            "(bvneg x)".to_string(),
            format!("(bvmul x (_ bv{} {width}))", (1u128 << width) - 1),
            format!("(bvmul (_ bv{} {width}) x)", (1u128 << width) - 1),
        ] {
            for expression in [
                format!("(bvadd (bvadd c x) {negative})"),
                format!("(bvadd x (bvadd {negative} c))"),
            ] {
                let mut session = session();
                let script = format!(
                    "(declare-const x (_ BitVec {width})) (declare-const c (_ BitVec {width}))
                     (declare-const z (_ BitVec {width}))
                     (assert (= c (_ bv3 {width}))) (assert (= z {expression})) (check-sat)"
                );
                assert_eq!(run(&mut session, &script), [CheckStatus::Sat]);
                assert_eq!(
                    value(&mut session, "z"),
                    format!("#b{:0width$b}", 3, width = width as usize)
                );
                assert_eq!(
                    run(&mut session, "(assert (not (= z c))) (check-sat)"),
                    [CheckStatus::Unsat]
                );
            }
        }
    }
}
