#[test]
fn intrinsic_widths_and_literal_descriptors_stay_live_after_reset_assertions() {
    let mut session = bv_session();
    let literal = session.bit_vector_literal("123", 16).unwrap();
    let sort = session.term_sort(literal).unwrap();
    let operator = session.term(literal).unwrap().operator;
    command(&mut session, "(declare-const x (_ BitVec 16))");
    let declaration = session.lookup_declaration("x").unwrap();
    session.reset_assertions().unwrap();
    assert_eq!(session.bit_vector_width(sort).unwrap(), Some(16));
    assert_eq!(session.construct(operator, &[]).unwrap(), literal);
    assert_eq!(session.term_sort(literal).unwrap(), sort);
    assert!(session.apply(declaration, &[]).is_err());
    assert_eq!(
        session.check(&[], CheckLimits::default()).unwrap(),
        CheckStatus::Sat
    );
    session.reset().unwrap();
    assert!(session.term(literal).is_err());
}

#[test]
fn native_nary_normalization_matches_text_and_checks_all_prefix_widths_first() {
    let mut session = bv_session();
    let x = session.bit_vector_literal("1", 8).unwrap();
    let y = session.bit_vector_literal("2", 8).unwrap();
    let z = session.bit_vector_literal("3", 8).unwrap();
    for (operator, expression) in [
        (B::Add, "(bvadd #x01 #x02 #x03)"),
        (B::Equal, "(= #x01 #x02 #x03)"),
        (B::Concat, "(concat #x01 #x02 #x03)"),
    ] {
        let native = session.bit_vector_apply(operator, &[x, y, z]).unwrap();
        assert_eq!(native, term(&mut session, expression));
    }
    let truth = session.bool_const(true).unwrap();
    let falsehood = session.bool_const(false).unwrap();
    let native = session
        .bit_vector_apply(B::Implies, &[truth, falsehood, truth])
        .unwrap();
    let parsed = term(&mut session, "(=> true false true)");
    assert_eq!(native, parsed);
    let operands: Vec<_> = session.term(parsed).unwrap().arguments().collect();
    assert_eq!(operands[0], truth);
    assert_eq!(
        session.term(operands[1]).unwrap().operator,
        Operator::Implies
    );
    let narrow = session.bit_vector_literal("1", 3).unwrap();
    let concatenated = session.bit_vector_apply(B::Concat, &[x, narrow]).unwrap();
    assert_eq!(concatenated, term(&mut session, "(concat #x01 #b001)"));
    assert_eq!(
        descriptor(&session, concatenated).arguments,
        vec![
            session.term_sort(x).unwrap(),
            session.term_sort(narrow).unwrap()
        ]
    );
    let equality = session.bit_vector_apply(B::Equal, &[x, y, z]).unwrap();
    assert_eq!(session.term(equality).unwrap().operator, Operator::And);
    let huge = session.bit_vector_literal("0", u32::MAX - 1).unwrap();
    let one = session.bit_vector_literal("0", 1).unwrap();
    let before = session.stats();
    assert!(session
        .bit_vector_apply(B::Concat, &[huge, one, one])
        .is_err());
    assert_eq!(session.stats(), before);
}

#[test]
fn logic_selection_clears_old_uf_answer_and_rejects_late_changes_atomically() {
    let mut session = Session::new();
    assert_eq!(
        session.check(&[], CheckLimits::default()).unwrap(),
        CheckStatus::Sat
    );
    session.set_logic(Logic::QfBv).unwrap();
    assert_eq!(session.check_status(), None);
    assert_eq!(session.current_model_handle(), None);
    command(&mut session, "(declare-const x (_ BitVec 8))");
    assert_eq!(
        session.check(&[], CheckLimits::default()).unwrap(),
        CheckStatus::Sat
    );
    let before = (
        session.stats(),
        session.query_generation(),
        session.config(),
        session.check_status(),
    );
    assert!(session.set_logic(Logic::QfUf).is_err());
    assert_eq!(
        (
            session.stats(),
            session.query_generation(),
            session.config(),
            session.check_status()
        ),
        before
    );
}

#[test]
fn unsupported_operator_signatures_cannot_become_uf_or_boolean_terms() {
    let mut session = bv_session();
    command(&mut session, "(declare-const x (_ BitVec 8))");
    for expression in [
        "(bv2nat x)",
        "(bv2int x)",
        "(ubv_to_int x)",
        "(sbv_to_int x)",
        "((_ int2bv 8) 1)",
        "((_ int_to_bv 8) 1)",
        "((_ rotate 1) x)",
        "(bvunknown x)",
        "(select x x)",
        "(store x x x)",
        "(bvsadd_overflow x x)",
        "(bvuadd_overflow x x)",
    ] {
        let before = (session.stats(), session.query_generation());
        assert!(
            elaborate(&mut session, form(expression)).is_err(),
            "{expression}"
        );
        assert_eq!(
            (session.stats(), session.query_generation()),
            before,
            "{expression}"
        );
    }
}

#[test]
fn borrowed_cli_command_path_preserves_exact_identity_with_both_record_policies() {
    use axiom_smt::command::{execute_node, SourceRecords};
    use axiom_smt::reader::Syntax;
    for records in [SourceRecords::Retained, SourceRecords::Omitted] {
        let mut session = bv_session();
        let assertion = form("(assert (= ((_ extract 9 2) ((_ zero_extend 5) #b00101)) #x01))");
        let syntax = Syntax::from_tree(&assertion);
        let config = session.config();
        execute_node(
            &mut session,
            syntax.root(),
            CheckLimits::default(),
            config,
            records,
        )
        .unwrap();
        let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
        let root = snapshot.assertions().first().unwrap().term;
        let extraction = snapshot.term(root).unwrap().arguments[0];
        let Operator::BitVector(operation) = snapshot.term(extraction).unwrap().operator else {
            panic!("indexed extraction")
        };
        let metadata = snapshot.bit_vector_descriptor(operation).unwrap();
        assert_eq!(metadata.operator, Some(B::Extract(9, 2)));
        assert_eq!(metadata.width, Some(8));
        let extension = snapshot.term(extraction).unwrap().arguments[0];
        let Operator::BitVector(operation) = snapshot.term(extension).unwrap().operator else {
            panic!("indexed extension")
        };
        assert_eq!(
            snapshot.bit_vector_descriptor(operation).unwrap().operator,
            Some(B::ZeroExtend(5))
        );
        let literal = snapshot.term(extension).unwrap().arguments[0];
        let Operator::BitVector(operation) = snapshot.term(literal).unwrap().operator else {
            panic!("exact literal")
        };
        let literal = snapshot.bit_vector_descriptor(operation).unwrap();
        assert_eq!(literal.literal.as_deref(), Some("5"));
        assert_eq!(literal.width, Some(5));
    }
}

#[test]
fn unsupported_operator_refusal_cannot_be_replaced_by_a_known_operation() {
    let mut session = bv_session();
    let before = (session.stats(), session.query_generation());
    assert!(elaborate(&mut session, form("(bvunknown #b1)")).is_err());
    assert_eq!((session.stats(), session.query_generation()), before);
}

#[test]
fn each_nonempty_session_component_blocks_logic_change_without_mutation() {
    let setups: [fn(&mut Session); 5] = [
        |session| {
            commands(session, "(declare-const p Bool)");
        },
        |session| {
            commands(session, "(define-fun p () Bool true)");
        },
        |session| {
            commands(session, "(assert false)");
        },
        |session| {
            session.push(1).unwrap();
        },
        |session| {
            session.bit_vector_sort(7).unwrap();
        },
    ];
    for setup in setups {
        let mut session = bv_session();
        setup(&mut session);
        let before = (
            session.stats(),
            session.query_generation(),
            session.config(),
        );
        session.set_logic(Logic::QfBv).unwrap();
        assert_eq!(
            (
                session.stats(),
                session.query_generation(),
                session.config()
            ),
            before
        );
        assert!(session.set_logic(Logic::QfUf).is_err());
        assert_eq!(
            (
                session.stats(),
                session.query_generation(),
                session.config()
            ),
            before
        );
    }
}

#[test]
fn shared_prepared_nodes_expand_once_and_parametric_definition_instances_are_admitted() {
    let mut session = bv_session();
    let mut shared = "true".to_owned();
    for _ in 0..18 {
        shared = format!("(let ((p {shared})) (xor p p))");
    }
    let shared = term(&mut session, &shared);
    assert_eq!(session.term_sort(shared).unwrap(), session.bool_sort());
    define_fun(
        &mut session,
        form("(define-fun f0 ((x (_ BitVec 1))) (_ BitVec 1) x)"),
    )
    .unwrap();
    for depth in 1..=15 {
        let previous = depth - 1;
        let definition = format!("(define-fun f{depth} ((x (_ BitVec 1))) (_ BitVec 1) (bvxor (f{previous} x) (f{previous} (bvnot x))))");
        define_fun(&mut session, form(&definition)).unwrap();
    }
    // The same 2^15 instances written out with one `let` per level binding that level's argument.
    fn expansion(depth: usize, argument: String) -> String {
        if depth == 0 {
            return argument;
        }
        format!(
            "(let ((y{depth} {argument})) (bvxor {} {}))",
            expansion(depth - 1, format!("y{depth}")),
            expansion(depth - 1, format!("(bvnot y{depth})"))
        )
    }
    let calls = elaborate(&mut session, form("(f15 #b0)")).unwrap();
    let written = elaborate(&mut session, form(&expansion(15, "#b0".to_owned()))).unwrap();
    assert_eq!(calls.term, written.term);
}

#[test]
fn definition_templates_preserve_each_core_operator_and_each_parameter_position() {
    for (body, expected) in [
        ("(not true)", Operator::Not),
        ("(and true false)", Operator::And),
        ("(or true false)", Operator::Or),
        ("(xor true false)", Operator::Xor),
        ("(=> true false)", Operator::Implies),
        ("(= #b1 #b0)", Operator::Equal),
        ("(distinct #b1 #b0)", Operator::Distinct),
        ("(ite true false true)", Operator::Ite),
        ("true", Operator::BoolConst(true)),
    ] {
        let mut session = bv_session();
        define_fun(
            &mut session,
            form(&format!("(define-fun f () Bool {body})")),
        )
        .unwrap();
        let result = term(&mut session, "f");
        assert_eq!(session.term(result).unwrap().operator, expected, "{body}");
    }
    let mut session = bv_session();
    command(&mut session, "(declare-const free (_ BitVec 8))");
    define_fun(
        &mut session,
        form("(define-fun captured () (_ BitVec 8) free)"),
    )
    .unwrap();
    let captured = term(&mut session, "captured");
    assert_eq!(
        session.term(captured).unwrap().operator,
        Operator::Apply(session.lookup_declaration("free").unwrap())
    );
    define_fun(
        &mut session,
        form("(define-fun subtract ((a (_ BitVec 8)) (b (_ BitVec 8))) (_ BitVec 8) (bvsub a b))"),
    )
    .unwrap();
    let result = term(&mut session, "(subtract #x01 #x02)");
    assert_eq!(descriptor(&session, result).operator, Some(B::Subtract));
    let arguments: Vec<_> = session.term(result).unwrap().arguments().collect();
    assert_eq!(
        descriptor(&session, arguments[0]).literal.as_deref(),
        Some("1")
    );
    assert_eq!(
        descriptor(&session, arguments[1]).literal.as_deref(),
        Some("2")
    );
    commands(&mut session, "(define-fun predicate () Bool (bvult free #xff))(check-sat-assuming (predicate (not predicate)))");
}
