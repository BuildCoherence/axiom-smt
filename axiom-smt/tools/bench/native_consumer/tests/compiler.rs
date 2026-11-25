use axiom_native_consumer::compiler::compile;
use axiom_native_consumer::trace::{OpRow, Trace};

fn fixture(name: &str) -> (&'static [u8], &'static str) {
    match name {
        "sat" => (
            include_bytes!("fixtures/sat_shape.smt2"),
            include_str!("fixtures/sat_shape.capture.tsv"),
        ),
        "unsat" => (
            include_bytes!("fixtures/unsat_shape.smt2"),
            include_str!("fixtures/unsat_shape.capture.tsv"),
        ),
        "scopes" => (
            include_bytes!("fixtures/scopes.smt2"),
            include_str!("fixtures/scopes.capture.tsv"),
        ),
        "let" => (
            include_bytes!("fixtures/let_origin.smt2"),
            include_str!("fixtures/let_origin.capture.tsv"),
        ),
        "timeout" => (
            include_bytes!("fixtures/timeout.smt2"),
            include_str!("fixtures/timeout.capture.tsv"),
        ),
        "nonliteral" => (
            include_bytes!("fixtures/nonliteral_assumption.smt2"),
            include_str!("fixtures/nonliteral_assumption.capture.tsv"),
        ),
        "malformed" => (
            include_bytes!("fixtures/malformed.smt2"),
            include_str!("fixtures/malformed.capture.tsv"),
        ),
        "unsupported" => (
            include_bytes!("fixtures/unsupported.smt2"),
            include_str!("fixtures/unsupported.capture.tsv"),
        ),
        _ => panic!("unknown fixture"),
    }
}

fn trace(name: &str) -> Trace {
    let (source, capture) = fixture(name);
    compile(source.to_vec(), capture).unwrap()
}

#[test]
fn sat_and_euf_unsat_shapes_compile_without_solving() {
    let sat = trace("sat");
    let unsat = trace("unsat");
    assert_eq!(sat.checks, 1);
    assert_eq!(unsat.checks, 1);
    assert!(sat.terms.iter().any(|term| term.operator == "ite"));
    assert!(sat.terms.iter().any(|term| term.operator == "apply:4"));
    assert!(sat.operations.iter().any(|op| op.kind == "define-fun"));
    assert_eq!(
        unsat
            .operations
            .iter()
            .filter(|op| op.kind == "assert")
            .count(),
        2
    );
    assert!(unsat.terms.iter().any(|term| term.operator == "not"));
}

#[test]
fn let_and_definition_origins_point_to_original_source() {
    let trace = trace("let");
    let origin = trace.origins.first().unwrap();
    assert!(!origin.bindings.is_empty());
    assert!(!origin.substitutions.is_empty());
    assert!(!origin.expansions.is_empty());
    assert_eq!(trace.operations[origin.operation].kind, "assert");
    let text = trace.render();
    assert_eq!(
        Trace::parse(&text, fixture("let").0.len())
            .unwrap()
            .render(),
        text
    );
}

#[test]
fn scopes_redeclaration_repetition_and_generation_normalization_are_retained() {
    let trace = trace("scopes");
    assert_eq!(trace.checks, 5);
    assert_eq!(
        trace
            .declarations
            .iter()
            .filter(|(_, name, _, _)| name == "z")
            .count(),
        4
    );
    let first_check = trace
        .operations
        .iter()
        .find(|op| op.kind == "check-sat")
        .unwrap();
    assert_eq!((first_check.raw_after, first_check.native_after), (3, 2));
    assert_eq!(first_check.data, "0,2,1,-:");
    let second_check = trace
        .operations
        .iter()
        .filter(|op| op.kind == "check-sat")
        .nth(1)
        .unwrap();
    assert_eq!(second_check.data, "1,4,3,-:");
    let assuming = trace
        .operations
        .iter()
        .find(|op| op.kind == "check-sat-assuming")
        .unwrap();
    let assumption_data = assuming.data.split_once(':').unwrap().1;
    let roots = assumption_data.split(',').collect::<Vec<_>>();
    assert_eq!(roots.len(), 3);
    assert_eq!(roots[0], roots[1]);
    assert!(roots[2].contains(":1:"));
    let rendered = trace.render();
    assert_eq!(
        Trace::parse(&rendered, fixture("scopes").0.len())
            .unwrap()
            .render(),
        rendered
    );
}

#[test]
fn check_timeout_is_retained_as_typed_check_limit() {
    let trace = trace("timeout");
    let check = trace
        .operations
        .iter()
        .find(|op| op.kind == "check-sat")
        .unwrap();
    assert_eq!(check.data, "0,1,1,25:");
    assert!(Trace::parse(&trace.render(), fixture("timeout").0.len()).is_ok());
}

#[test]
fn defined_compound_assumption_has_exact_unrepresentable_reason() {
    let (source, capture) = fixture("nonliteral");
    let error = compile(source.to_vec(), capture).unwrap_err();
    assert_eq!(
        error,
        "UNREPRESENTABLE:defined-symbol assumption expands to nonliteral native assumption"
    );
}

#[test]
fn rejected_and_malformed_capture_are_not_compiler_supported_traces() {
    for name in ["malformed", "unsupported"] {
        let (source, capture) = fixture(name);
        assert!(compile(source.to_vec(), capture)
            .unwrap_err()
            .contains("capture not complete"));
    }
}

#[test]
fn corrupt_operation_order_identity_scope_reference_and_redeclaration_fail() {
    let original = trace("scopes");
    let source_len = fixture("scopes").0.len();
    let mut corrupt = original.clone();
    corrupt.operations.swap(0, 1);
    assert!(corrupt.validate(source_len).is_err());

    let mut corrupt = original.clone();
    corrupt.operations[0].source_id = Some(999);
    assert!(corrupt.validate(source_len).is_err());

    let mut corrupt = original.clone();
    corrupt
        .operations
        .iter_mut()
        .find(|op| op.kind == "pop")
        .unwrap()
        .data = "99".into();
    assert!(corrupt.validate(source_len).is_err());

    let mut corrupt = original.clone();
    corrupt
        .terms
        .iter_mut()
        .find(|term| !term.arguments.is_empty())
        .unwrap()
        .arguments[0] = usize::MAX;
    assert!(corrupt.validate(source_len).is_err());

    let mut corrupt = original.clone();
    corrupt
        .declarations
        .iter_mut()
        .find(|(_, name, _, _)| name == "z")
        .unwrap()
        .1 = "p".into();
    assert!(corrupt.validate(source_len).is_err());
}

#[test]
fn capture_comparison_rejects_missing_or_reordered_mutation() {
    let (source, capture) = fixture("scopes");
    let altered = capture.replacen("qassert\t1\t1", "qassert\t1\t999", 1);
    assert!(compile(source.to_vec(), &altered)
        .unwrap_err()
        .contains("CLI query differs"));

    let mut missing = trace("scopes");
    let assert_after_first_check = missing
        .operations
        .iter()
        .position(|op| op.kind == "assert" && op.start > 60)
        .unwrap();
    missing.operations.remove(assert_after_first_check);
    assert!(missing.validate(source.len()).is_err());

    let mut reordered = trace("scopes");
    let second_check = reordered
        .operations
        .iter()
        .position(|op| op.kind == "check-sat" && op.start > 60)
        .unwrap();
    reordered.operations.swap(second_check - 1, second_check);
    assert!(reordered.validate(source.len()).is_err());
}

#[test]
fn source_symbol_ids_and_ordered_expansion_origins_are_validated() {
    let mut declarations = trace("scopes");
    let first = declarations.declarations[1].0;
    declarations.declarations[1].0 = declarations.declarations[2].0;
    declarations.declarations[2].0 = first;
    assert!(
        Trace::parse(&declarations.render(), fixture("scopes").0.len())
            .unwrap_err()
            .contains("declaration identity")
    );

    let mut definitions = trace("sat");
    let first = definitions.definitions[0].0;
    definitions.definitions[0].0 = definitions.definitions[1].0;
    definitions.definitions[1].0 = first;
    assert!(Trace::parse(&definitions.render(), fixture("sat").0.len())
        .unwrap_err()
        .contains("definition identity"));

    let mut origins = trace("sat");
    assert_eq!(origins.origins[0].expansions[0].0, 2);
    origins.origins[0].expansions[0].0 = 1;
    assert!(Trace::parse(&origins.render(), fixture("sat").0.len())
        .unwrap_err()
        .contains("origin expansions differ"));

    let mut assumption = trace("scopes");
    let origin = assumption
        .origins
        .iter_mut()
        .find(|origin| assumption.operations[origin.operation].kind == "check-sat-assuming")
        .unwrap();
    origin.expansions.push((1, origin.start, origin.end));
    assert!(
        Trace::parse(&assumption.render(), fixture("scopes").0.len())
            .unwrap_err()
            .contains("origin expansions differ")
    );
}

#[test]
fn compact_scope_counts_use_checked_sparse_depth() {
    let mut corrupt = trace("scopes");
    corrupt
        .operations
        .iter_mut()
        .find(|op| op.kind == "push")
        .unwrap()
        .data = "100000000".into();
    assert!(Trace::parse(&corrupt.render(), fixture("scopes").0.len()).is_ok());

    let mut balanced = Trace::default();
    for (ordinal, kind, count) in [(0, "push", "100000000"), (1, "pop", "100000000")] {
        balanced.operations.push(OpRow {
            ordinal,
            kind: kind.into(),
            start: ordinal,
            end: ordinal + 1,
            source_id: None,
            raw_before: ordinal as u64,
            raw_after: ordinal as u64 + 1,
            native_before: ordinal as u64,
            native_after: ordinal as u64 + 1,
            data: count.into(),
        });
    }
    assert!(Trace::parse(&balanced.render(), 2).is_ok());
    balanced.operations[0].data = usize::MAX.to_string();
    assert!(Trace::parse(&balanced.render(), 2)
        .unwrap_err()
        .contains("scope overflow"));
    balanced.operations[0].data = "1".into();
    assert!(Trace::parse(&balanced.render(), 2)
        .unwrap_err()
        .contains("scope underflow"));
}
