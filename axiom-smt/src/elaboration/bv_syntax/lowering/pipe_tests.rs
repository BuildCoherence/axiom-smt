#[test]
fn file_pipe_construction_uses_runtime_control_instead_of_the_former_fixed_caps() {
    crate::engine::aig::resource_tests::assert_lowers_beyond_former_limits(&budget());
}

#[cfg(feature = "certify")]
#[test]
fn certificate_veto_in_the_file_pipe_is_reasoned_unknown_and_next_query_recovers() {
    let script = "(set-logic QF_BV)(declare-const x (_ BitVec 1))(assert (= x #b0))(assert (= x #b1))(check-sat)";
    let control = CheckControl::new(&CheckLimits::default());
    let input = read(&mut script.as_bytes(), &control, usize::MAX).unwrap();
    crate::engine::encode::set_certificate_fault("final-conflict");
    let error = answer_profiled(&input, &control, usize::MAX).unwrap_err();
    assert!(matches!(error, PipeFailure::Certificate { .. }));
    assert_eq!(status(&error), "UNKNOWN_CERTIFICATE");
    let reason = detail(&error);
    assert!(reason.contains("Certificate("), "{reason}");
    assert!(reason.contains("certificate_ns"), "{reason}");
    let (state, model, _) = answer_profiled(&input, &control, usize::MAX).unwrap();
    assert_eq!(state, "unsat");
    assert!(model.is_empty());
}

#[test]
fn original_names_receive_the_checked_model() {
    let script = "(set-logic QF_BV)(declare-const z (_ BitVec 3))(declare-const a (_ BitVec 3))(declare-const |b c| Bool)(declare-const unused (_ BitVec 200))(assert (= z #b110))(assert (= a #b001))(assert |b c|)(check-sat)";
    let control = CheckControl::new(&CheckLimits::default());
    let input = read(&mut script.as_bytes(), &control, usize::MAX).unwrap();
    let (state, model) = answer(&input, &control, usize::MAX).unwrap();
    assert_eq!(state, "sat");
    assert!(model.contains("(assert (= |a| #b001))"), "{model}");
    assert!(model.contains("(assert (= |z| #b110))"), "{model}");
    assert!(model.contains("(assert (= |b c| true))"), "{model}");
    assert!(
        model.contains("(assert (= |unused| (_ bv0 200)))"),
        "{model}"
    );
}

/// The preprocessing passes run inside the pipe: an asserted definition is substituted, the
/// simplified constraint is decided, and the model is reconstructed on the original problem.
/// The default certify configuration checks root normalization, substitution, and embedded constraints before solving;
/// the reconstructed model is checked against the original problem.
#[test]
fn asserted_definitions_substitute_and_reconstruct_in_the_pipe() {
    let script = "(set-logic QF_BV)(declare-const x (_ BitVec 4))(declare-const y (_ BitVec 4))(assert (= x #b0001))(assert (= y #b0010))(assert (= (bvadd x y) #b0011))(check-sat)";
    let control = CheckControl::new(&CheckLimits::default());
    let input = read(&mut script.as_bytes(), &control, usize::MAX).unwrap();
    let (state, model) = answer(&input, &control, usize::MAX).unwrap();
    assert_eq!(state, "sat");
    assert!(model.contains("(assert (= |x| #b0001))"), "{model}");
    assert!(model.contains("(assert (= |y| #b0010))"), "{model}");
}

#[test]
fn unused_declared_width_serializes_an_exact_zero() {
    let script = "(declare-const unused (_ BitVec 4294967295))(assert true)";
    let control = CheckControl::new(&CheckLimits::default());
    let input = read(&mut script.as_bytes(), &control, usize::MAX).unwrap();
    let (_, lowered, problem) = source_problem(&input, &control, usize::MAX).unwrap();
    let (outcome, _) = decide_bv_with_limits(
        &problem,
        &budget(),
        &ComposeLimits::for_budget(&budget()),
        &control,
    )
    .unwrap();
    let BvOutcome::Satisfiable(candidate) = outcome else {
        panic!("sat")
    };
    assert_eq!(
        model(&candidate, &lowered).unwrap(),
        "(assert (= |unused| (_ bv0 4294967295)))"
    );
}

#[test]
fn stopped_model_serialization_returns_no_model() {
    let script = "(declare-const x (_ BitVec 65))(assert (= x (_ bv1 65)))";
    let control = CheckControl::new(&CheckLimits::default());
    let input = read(&mut script.as_bytes(), &control, usize::MAX).unwrap();
    let (_, lowered, problem) = source_problem(&input, &control, usize::MAX).unwrap();
    let (outcome, _) = decide_bv_with_limits(
        &problem,
        &budget(),
        &ComposeLimits::for_budget(&budget()),
        &control,
    )
    .unwrap();
    let BvOutcome::Satisfiable(candidate) = outcome else {
        panic!("sat")
    };
    let token = crate::query::CancellationToken::new();
    token.cancel();
    let stopped = CheckControl::new(&CheckLimits {
        cancellation: Some(token),
        ..CheckLimits::default()
    });
    assert!(matches!(
        model_controlled(&candidate, &lowered, &stopped),
        Err(PipeFailure::Stopped(StopReason::Cancelled))
    ));
}

#[test]
fn wide_constants_and_bitwise_results_are_checked() {
    let control = CheckControl::new(&CheckLimits::default());
    for script in [
        "(assert (= #b00000 #b00001))",
        "(assert (= (bvand #b00 #b01) #b01))",
    ] {
        let input = read(&mut script.as_bytes(), &control, usize::MAX).unwrap();
        assert_eq!(answer(&input, &control, usize::MAX).unwrap().0, "unsat");
    }
}

#[test]
fn unused_arguments_keep_only_executed_lowering_refusals() {
    let prefix =
        "(declare-const wide (_ BitVec 8))(define-fun f ((unused (_ BitVec 8))) Bool true)";
    for term in ["(bvnot wide)", "(bvshl wide wide)"] {
        let script = format!("{prefix}(assert (f {term}))");
        let control = CheckControl::new(&CheckLimits::default());
        let input = read(&mut script.as_bytes(), &control, usize::MAX).unwrap();
        assert!(reachable_causes(&input, &control).unwrap().is_empty());
        assert_eq!(answer(&input, &control, usize::MAX).unwrap().0, "sat");
    }
}

#[test]
fn division_answers_are_checked() {
    for operator in [
        Operator::Udiv,
        Operator::Urem,
        Operator::Sdiv,
        Operator::Srem,
        Operator::Smod,
    ] {
        let expected = if matches!(operator, Operator::Udiv | Operator::Sdiv) {
            "#b00000"
        } else {
            "#b00001"
        };
        for satisfiable in [true, false] {
            let relation = if satisfiable { "=" } else { "distinct" };
            let script = format!(
                "(assert ({relation} ({} #b00001 #b00010) {expected}))",
                operator.name()
            );
            let control = CheckControl::new(&CheckLimits::default());
            let input = read(&mut script.as_bytes(), &control, usize::MAX).unwrap();
            let (state, _, metrics) = answer_profiled(&input, &control, usize::MAX).unwrap();
            assert_eq!(
                state,
                if satisfiable { "sat" } else { "unsat" },
                "{}",
                operator.name()
            );
            #[cfg(feature = "certify")]
            {
                assert_eq!(metrics.operations_above_four, metrics.compare_accepted);
                assert!(metrics.compare_accepted > 0);
            }
            #[cfg(not(feature = "certify"))]
            {
                assert_eq!(metrics.compare_accepted, 0);
                assert_eq!(metrics.compare_ns, 0);
            }
        }
    }
}

#[test]
fn every_shape_category_is_checked_and_distinct_arity_stays_refused() {
    let names = [
        "bvnot",
        "bvand",
        "bvor",
        "bvxor",
        "bvnand",
        "bvnor",
        "bvxnor",
        "concat",
        "extract",
        "repeat",
        "zero_extend",
        "sign_extend",
        "rotate_left",
        "rotate_right",
    ];
    let mut tested = 0;
    for row in include_str!("../../../../tests/fixtures/bv-text/hand.tsv")
        .lines()
        .take(51)
    {
        let fields: Vec<_> = row.split('\t').collect();
        if !names.contains(&fields[4]) {
            continue;
        }
        let script = format!("(assert (= {} {}))", fields[1], fields[1]);
        let control = CheckControl::new(&CheckLimits::default());
        let input = read(&mut script.as_bytes(), &control, usize::MAX).unwrap();
        assert!(reachable_causes(&input, &control).unwrap().is_empty());
        let (state, _, metrics) = answer_profiled(&input, &control, usize::MAX).unwrap();
        assert_eq!(state, "sat", "{row}");
        #[cfg(feature = "certify")]
        assert_eq!(metrics.operations_above_four, metrics.compare_accepted);
        #[cfg(not(feature = "certify"))]
        {
            assert_eq!(metrics.compare_accepted, 0);
            assert_eq!(metrics.compare_ns, 0);
        }
        tested += 1;
    }
    assert_eq!(tested, 14);
    let script = "(assert (distinct #b00 #b01 #b10 #b11))";
    let control = CheckControl::new(&CheckLimits::default());
    let input = read(&mut script.as_bytes(), &control, usize::MAX).unwrap();
    assert_eq!(
        reachable_causes(&input, &control).unwrap(),
        BTreeSet::from(["distinct-arity".into()])
    );
    let error = answer(&input, &control, usize::MAX).unwrap_err();
    #[cfg(feature = "certify")]
    let error = match error {
        PipeFailure::Measured { failure, .. } => *failure,
        error => error,
    };
    assert!(matches!(
        error,
        PipeFailure::NotAdmittedToday(Admission::Operation {
            kind: IrKind::Ground(Ground::Distinct),
            reason: BvOpError::ArityMismatch { got: 4, .. }
        })
    ));
}

// A check that finds the circuit or model wrong is a defect row, not a
// refusal: the census counts it apart from not-admitted rows.

fn defect_arena() -> IrArena {
    let context = Context::new();
    IrArena::try_new(context.bool_sort()).unwrap()
}

#[test]
fn rejected_root_normalization_is_a_check_defect() {
    let arena = defect_arena();
    assert_check_defect(
        ComposeError::RootNormalization(crate::certify::bv_roots::Error::InvalidRecord),
        &arena,
    );
}

fn defect_node_id() -> (IrArena, IrId) {
    let mut context = Context::new();
    let sort = context.bool_sort();
    let mut arena = IrArena::try_new(sort).unwrap();
    let declaration = context.declare("x", &[], sort).unwrap();
    let id = arena
        .intern_application(declaration, &[], sort, &[])
        .unwrap();
    (arena, id)
}

fn assert_check_defect(error: ComposeError, arena: &IrArena) {
    let expected = error.clone();
    let failure = compose_error(error, arena);
    assert!(
        matches!(&failure, PipeFailure::Check(got) if got == &expected),
        "the wrong circuit or model must reach the pipe as a check defect: {expected:?}"
    );
    assert_eq!(status(&failure), "DEFECT");
    assert!(detail(&failure).starts_with("check: "));
}

fn check_rejection(script: &str, mutate: impl FnOnce(&mut CompiledBv)) -> ComposeError {
    let control = CheckControl::new(&CheckLimits::default());
    let input = read(&mut script.as_bytes(), &control, usize::MAX).unwrap();
    let (_, _, problem) = source_problem(&input, &control, usize::MAX).unwrap();
    let mut compiled = compile_bv(&problem, &budget(), &control).unwrap();
    mutate(&mut compiled);
    match check_compiled(&compiled, &control) {
        Err(error) => error,
        Ok(_) => panic!("the planted wrong circuit was accepted"),
    }
}

#[test]
fn value_mismatch_reaches_the_defect_status() {
    let (arena, id) = defect_node_id();
    assert_check_defect(ComposeError::ValueMismatch(id), &arena);
}

#[test]
fn root_false_reaches_the_defect_status() {
    let arena = defect_arena();
    assert_check_defect(ComposeError::RootFalse(0), &arena);
}

#[test]
fn evaluator_artifact_reaches_the_defect_status() {
    let arena = defect_arena();
    let error = ComposeError::EvaluatorArtifact {
        node: 0,
        reason: crate::certify::bv_eval::BvArtifactReason::MissingValue,
    };
    assert_check_defect(error, &arena);
}

#[test]
fn payload_changed_reaches_the_defect_status() {
    let arena = defect_arena();
    assert_check_defect(ComposeError::PayloadChanged, &arena);
}

#[test]
fn operation_binding_changed_reaches_the_defect_status() {
    let arena = defect_arena();
    assert_check_defect(ComposeError::OperationBindingChanged, &arena);
}

#[test]
fn manifest_changed_stays_not_admitted() {
    let arena = defect_arena();
    let failure = compose_error(ComposeError::ManifestChanged, &arena);
    assert!(matches!(
        failure,
        PipeFailure::NotAdmittedToday(Admission::Check(ComposeError::ManifestChanged))
    ));
    assert_eq!(status(&failure), "NOT_ADMITTED_TODAY");
}

#[test]
fn gate_check_rejection_reaches_the_defect_status() {
    let script =
        "(declare-const x (_ BitVec 8))(declare-const y (_ BitVec 8))(assert (= (bvand x y) \
         (bvand x y)))";
    let error = check_rejection(script, |compiled| {
        let gate = compiled
            .payload
            .wires
            .iter_mut()
            .find_map(|wire| {
                if let BitWire::And(_, right) = wire {
                    Some(right)
                } else {
                    None
                }
            })
            .expect("the compiled payload has an and gate");
        gate.negated = !gate.negated;
    });
    assert!(
        matches!(error, ComposeError::GateCheck(_)),
        "the changed gate must fail the gate check: {error:?}"
    );
    let arena = defect_arena();
    assert_check_defect(error, &arena);
}

#[test]
fn binding_rejected_reaches_the_defect_status() {
    let script =
        "(declare-const x (_ BitVec 8))(declare-const y (_ BitVec 8))(assert (= (bvand x y) \
         (bvor x y)))";
    // A circuit record missing from the compiled output, sealed as compiled: the binding check
    // rejects the circuit itself, not a later change to it.
    let error = check_rejection(script, |compiled| {
        assert!(!compiled.operations.is_empty());
        compiled.operations.remove(0);
        compiled.seal_operations_for_test();
    });
    assert!(
        matches!(error, ComposeError::BindingRejected(_)),
        "the missing circuit record must fail the binding check: {error:?}"
    );
    let arena = defect_arena();
    assert_check_defect(error, &arena);
}

#[test]
fn compare_result_mismatch_reaches_the_defect_status() {
    let control = CheckControl::new(&CheckLimits::default());
    let width: u32 = 5;
    let payload = BitBlast {
        wires: vec![BitWire::Input; width as usize],
        identities: (0..width).collect(),
        var_of: (0..width).collect(),
        roots: Vec::new(),
        clauses: Vec::new().into(),
        num_vars: width,
    };
    let accepted = check_bit_blast(&payload).expect("five inputs are an honest payload");
    let rec = BvOpRecord {
        op: BvOp::Add,
        width,
        operands: vec![
            (0..width)
                .map(|wire| {
                    BitRoot::Wire(WireLit {
                        wire,
                        negated: false,
                    })
                })
                .collect(),
            vec![BitRoot::False; width as usize],
        ],
        result: BvResult::Word(
            [
                vec![BitRoot::True],
                vec![BitRoot::False; width as usize - 1],
            ]
            .concat(),
        ),
        ident: 0,
    };
    let error = match check_bv_op_circuit_controlled(&accepted, &rec, 1_000_000, &control) {
        Err(error) => error,
        Ok(_) => panic!("the planted wrong circuit was accepted by the compare"),
    };
    assert!(
        matches!(error, CompareError::ResultMismatch { .. }),
        "the compare must name the wrong value: {error:?}"
    );
    let (arena, id) = defect_node_id();
    assert_check_defect(ComposeError::Compare(id, error), &arena);
}

#[test]
fn first_layer_word_mismatch_reaches_the_defect_status() {
    let payload = BitBlast {
        wires: vec![BitWire::Input, BitWire::Input],
        identities: vec![0, 1],
        var_of: vec![0, 1],
        roots: Vec::new(),
        clauses: Vec::new().into(),
        num_vars: 2,
    };
    let accepted = check_bit_blast(&payload).expect("two inputs are an honest payload");
    let rec = BvOpRecord {
        op: BvOp::Add,
        width: 2,
        operands: vec![
            vec![
                BitRoot::Wire(WireLit {
                    wire: 0,
                    negated: false,
                }),
                BitRoot::Wire(WireLit {
                    wire: 1,
                    negated: false,
                }),
            ],
            vec![BitRoot::False, BitRoot::False],
        ],
        result: BvResult::Word(vec![BitRoot::True, BitRoot::False]),
        ident: 0,
    };
    let error = match check_bv_op(&accepted, &rec) {
        Err(error) => error,
        Ok(_) => panic!("the planted wrong circuit was accepted by the first-layer check"),
    };
    assert!(
        matches!(error, BvOpError::WordMismatch { .. }),
        "the first-layer check must name the wrong value: {error:?}"
    );
    let (arena, id) = defect_node_id();
    assert_check_defect(ComposeError::FirstLayer(id, error), &arena);
}

#[test]
fn first_layer_predicate_mismatch_reaches_the_defect_status() {
    let payload = BitBlast {
        wires: vec![BitWire::Input, BitWire::Input],
        identities: vec![0, 1],
        var_of: vec![0, 1],
        roots: Vec::new(),
        clauses: Vec::new().into(),
        num_vars: 2,
    };
    let accepted = check_bit_blast(&payload).expect("two inputs are an honest payload");
    let rec = BvOpRecord {
        op: BvOp::Equal,
        width: 2,
        operands: vec![
            vec![
                BitRoot::Wire(WireLit {
                    wire: 0,
                    negated: false,
                }),
                BitRoot::Wire(WireLit {
                    wire: 1,
                    negated: false,
                }),
            ],
            vec![BitRoot::False, BitRoot::True],
        ],
        result: BvResult::Predicate(BitRoot::True),
        ident: 0,
    };
    let error = match check_bv_op(&accepted, &rec) {
        Err(error) => error,
        Ok(_) => panic!("the planted wrong circuit was accepted by the first-layer check"),
    };
    assert!(
        matches!(error, BvOpError::PredicateMismatch { .. }),
        "the first-layer check must name the wrong value: {error:?}"
    );
    let (arena, id) = defect_node_id();
    assert_check_defect(ComposeError::FirstLayer(id, error), &arena);
}

#[cfg(feature = "certify")]
#[test]
fn post_check_lower_budget_keeps_pipe_status_reason_and_timing() {
    let script = "(declare-const x (_ BitVec 4))(declare-const y (_ BitVec 4))(assert (bvult x y))";
    let control = CheckControl::new(&CheckLimits::default());
    let input = read(&mut script.as_bytes(), &control, usize::MAX).unwrap();
    let mut budget = budget();
    budget.max_vars = 0;
    let mut limits = ComposeLimits::for_budget(&budget);
    limits.max_nodes = 100_000;
    let error = answer_with_limits(&input, &control, usize::MAX, &budget, &limits).unwrap_err();
    assert_eq!(status(&error), "STOPPED");
    let reason = detail(&error);
    assert!(reason.starts_with("budget: Lower("), "{reason}");
    assert_eq!(reason.matches("metrics=").count(), 1);
    let PipeFailure::Measured { failure, metrics } = error else {
        panic!("post-check budget must retain timing");
    };
    assert!(matches!(
        *failure,
        PipeFailure::Budget(ComposeError::Lower(_))
    ));
    assert!(metrics.preprocess_check_ns > 0);
    assert!(metrics.decision_ns >= metrics.preprocess_check_ns);
}

#[cfg(feature = "certify")]
#[test]
fn stopped_model_serialization_preserves_decision_timing_in_pipe() {
    let script = "(declare-const x (_ BitVec 65))(assert (= x (_ bv1 65)))";
    let control = CheckControl::new(&CheckLimits::default());
    let input = read(&mut script.as_bytes(), &control, usize::MAX).unwrap();
    let (arena, lowered, problem) = source_problem(&input, &control, usize::MAX).unwrap();
    let (outcome, metrics) = decide_preprocessed_profiled(
        &problem,
        &budget(),
        &ComposeLimits::for_budget(&budget()),
        &control,
    );
    assert!(matches!(outcome, Ok(BvOutcome::Satisfiable(_))));
    assert!(metrics.preprocess_check_ns > 0);
    assert!(metrics.decision_ns >= metrics.preprocess_check_ns);
    let token = crate::query::CancellationToken::new();
    token.cancel();
    let stopped = CheckControl::new(&CheckLimits {
        cancellation: Some(token),
        ..CheckLimits::default()
    });
    let error = answer_from_outcome(outcome, metrics, &arena, &lowered, &stopped).unwrap_err();
    assert_eq!(status(&error), "STOPPED");
    assert!(detail(&error).starts_with("stopped: Cancelled; metrics="));
    let PipeFailure::Measured {
        failure,
        metrics: retained,
    } = error
    else {
        panic!("post-decision stop must retain timing");
    };
    assert!(matches!(
        *failure,
        PipeFailure::Stopped(StopReason::Cancelled)
    ));
    assert_eq!(*retained, metrics);
}

#[cfg(feature = "certify")]
#[test]
#[ignore]
fn preprocessing_stage_diagnostics() {
    use crate::engine::bv_preprocess::preprocessing_diagnostic;
    let paths = std::env::var("BV_DIAG_PATHS").expect("diagnostic path list");
    let output = std::env::var("BV_DIAG_OUTPUT").expect("diagnostic output");
    let milliseconds = std::env::var("BV_DIAG_MILLISECONDS")
        .unwrap_or("30000".into())
        .parse::<u64>()
        .unwrap();
    let arm = std::env::var("BV_DIAG_ARM").expect("explicit diagnostic arm");
    let mut stream = std::fs::File::create(output).unwrap();
    for path in std::fs::read_to_string(paths).unwrap().lines() {
        let source_control = CheckControl::new(&CheckLimits::default());
        let mut file = std::fs::File::open(path).unwrap();
        let input = read(&mut file, &source_control, usize::MAX).unwrap();
        let (_, _, problem) = source_problem(&input, &source_control, usize::MAX).unwrap();
        let budget = requested_budget();
        let mut limits = ComposeLimits::for_budget(&budget);
        if let Ok(work) = std::env::var("BV_DIAG_CHECK_WORK") {
            limits.max_nodes = work.parse().unwrap();
        }
        let control = CheckControl::new(&CheckLimits {
            timeout: Some(Duration::from_millis(milliseconds)),
            ..CheckLimits::default()
        });
        let data = preprocessing_diagnostic(&problem, &arm, &budget, &limits, &control);
        writeln!(stream, "{{\"path\":{path:?},\"arm\":{arm:?},\"diagnostic_timeout_ms\":{milliseconds},\"source_preparation_in_diagnostic_timer\":false,\"data\":{data}}}").unwrap();
        stream.flush().unwrap();
    }
}
