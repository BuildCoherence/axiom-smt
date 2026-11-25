use super::*;
use crate::query::CheckLimits;
use crate::reader::{ReadOutcome, SExpr, SExprReader, Syntax};

const DECLARATIONS: &str = "(set-logic QF_LIA)(declare-const x Int)(declare-const y Int)(declare-const a Int)(declare-const b Int)(declare-const p Bool)(define-fun inc ((v Int)) Int (+ v 1))(define-fun positive ((v Int)) Bool (> (inc v) 0))";

fn forms(text: &str) -> Vec<SExpr> {
    let mut reader = SExprReader::new("test");
    reader.feed(text.as_bytes()).unwrap();
    reader.finish();
    let mut forms = Vec::new();
    while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
        forms.push(form);
    }
    forms
}

fn same_debug<T: std::fmt::Debug>(actual: &[T], expected: &[T]) {
    assert_eq!(actual.len(), expected.len());
    for (actual, expected) in actual.iter().zip(expected) {
        assert_eq!(format!("{actual:?}"), format!("{expected:?}"));
    }
}

fn same_prepared(actual: &pipe::Prepared, expected: &pipe::Prepared) {
    assert_eq!(actual.status, expected.status);
    assert_eq!(actual.prepared_nodes, expected.prepared_nodes);
    let (actual, expected) = (&actual.originals, &expected.originals);
    same_debug(&actual.nodes, &expected.nodes);
    same_debug(&actual.symbols, &expected.symbols);
    assert_eq!(actual.roots, expected.roots);
    assert_eq!(actual.symbol_ids, expected.symbol_ids);
}

fn same_lowered(actual: &Lowered, expected: &Lowered) {
    assert_eq!(
        actual.input.integer_variables,
        expected.input.integer_variables
    );
    assert_eq!(
        actual.input.boolean_variables,
        expected.input.boolean_variables
    );
    same_debug(&actual.input.atoms, &expected.input.atoms);
    same_debug(&actual.input.nodes, &expected.input.nodes);
    assert_eq!(actual.input.assertions, expected.input.assertions);
    same_debug(&actual.claims, &expected.claims);
    same_debug(&actual.chains, &expected.chains);
    assert_eq!(actual.values.len(), expected.values.len());
    for (actual, expected) in actual.values.iter().zip(&expected.values) {
        match (actual, expected) {
            (Value::Integer(actual), Value::Integer(expected)) => {
                assert_eq!(format!("{actual:?}"), format!("{expected:?}"));
            }
            (Value::Boolean(actual), Value::Boolean(expected)) => assert_eq!(actual, expected),
            _ => panic!("different lowered value kinds"),
        }
    }
    assert_eq!(actual.integer_symbols, expected.integer_symbols);
    assert_eq!(actual.boolean_symbols, expected.boolean_symbols);
    assert_eq!(actual.original_roots, expected.original_roots);
    assert_eq!(actual.sources, expected.sources);
}

fn compare(
    bytes: &[u8],
    logic: super::super::RealSyntaxLogic,
    lemmas: &[Vec<SExpr>],
    meter: &mut Meter<'_>,
) -> Result<pipe::Prepared, Failure> {
    let mut reference = Meter {
        control: meter.control,
        used: meter.used,
        bound: meter.bound,
        bits: meter.bits,
    };
    let actual = refinement::prepare_mode(bytes, logic, lemmas, meter, false);
    let expected = refinement::prepare_mode(bytes, logic, lemmas, &mut reference, true);
    assert_eq!(meter.used, reference.used);
    match (&actual, &expected) {
        (Ok(actual), Ok(expected)) => {
            same_prepared(actual, expected);
            same_lowered(&actual.lowered, &expected.lowered);
        }
        (Err(actual), Err(expected)) => assert_eq!(actual, expected),
        (actual, expected) => panic!(
            "different preparation outcomes: {} {}",
            actual.is_ok(),
            expected.is_ok()
        ),
    }
    actual
}

pub(super) fn compare_source(
    bytes: &[u8],
    logic: super::super::RealSyntaxLogic,
    lemmas: &[Vec<SExpr>],
    meter: &mut Meter<'_>,
    path: &str,
) -> Result<pipe::Prepared, Failure> {
    let initial_work = meter.used;
    let outcome = compare(bytes, logic, lemmas, meter);
    std::fs::write(format!("{path}.smt2"), bytes).unwrap();
    let mut text = String::new();
    for clauses in lemmas {
        text.push('(');
        for clause in clauses {
            let syntax = Syntax::from_tree(clause);
            super::super::script::print_for_test(syntax.root(), &mut text);
        }
        text.push_str(")\n");
    }
    std::fs::write(format!("{path}.lemmas.smt2"), text).unwrap();
    let summary = match &outcome {
        Ok(prepared) => format!(
            "prepared nodes={} roots={} original_nodes={} lemmas={} work={}",
            prepared.prepared_nodes,
            prepared.originals.roots.len(),
            prepared.originals.nodes.len(),
            lemmas.len(),
            meter.used
        ),
        Err(error) => format!("identical error={error:?} work={}", meter.used),
    };
    let summary = format!(
        "{summary} logic={logic:?} bound={} bits={} initial_work={initial_work}\n",
        meter.bound, meter.bits
    );
    std::fs::write(path, summary).unwrap();
    let reason = meter
        .control
        .exhaust(crate::check_control::ResourceKind::Steps)
        .unwrap_err();
    Err(Failure::Stopped(reason))
}

#[test]
fn separate_terms_preserve_graphs_lowering_and_every_work_boundary() {
    let scripts = [
        format!("{DECLARATIONS}(assert (positive x))(assert (= (mod x 3) y))(assert (or p (= (ite p (inc x) y) (div y 2))))(check-sat)"),
        format!("{DECLARATIONS}(check-sat)"),
        format!("{DECLARATIONS}(assert (= x x))(assert (unknown x))(check-sat)"),
        "(set-logic QF_LIA)(declare-const x Real)(assert (= x x))(check-sat)".into(),
        "(set-logic QF_LIA)(declare-fun f (Int) Int)(assert true)(check-sat)".into(),
        "(set-logic QF_LRA)(declare-const x Real)(define-fun d () Real 1)(assert (= x d))(assert (= x d))(check-sat)".into(),
    ];
    let lemma_sets = [
        Vec::new(),
        vec![forms("(=> (= x y) (= a b))(= (inc x) (+ x 1))")],
    ];
    for script in &scripts {
        for lemmas in &lemma_sets {
            for bound in (0..256).chain([usize::MAX]) {
                let control = CheckControl::new(&CheckLimits::default());
                let mut meter = Meter {
                    control: &control,
                    used: 0,
                    bound,
                    bits: usize::MAX,
                };
                let logic = if script.contains("QF_LRA") {
                    super::super::RealSyntaxLogic::QfLra
                } else {
                    super::super::RealSyntaxLogic::QfLia
                };
                let _ = compare(script.as_bytes(), logic, lemmas, &mut meter);
            }
        }
    }
}

#[test]
fn later_terms_omit_the_definition_prefix_but_keep_its_work_charge() {
    let bytes = format!("{DECLARATIONS}(assert (positive x))(check-sat)");
    let control = CheckControl::new(&CheckLimits::default());
    let parsed = super::super::lowering::pipe::read_integer(
        &mut bytes.as_bytes(),
        &control,
        super::super::RealSyntaxLogic::QfLia,
    )
    .unwrap();
    let definitions =
        match super::super::prepare_definitions_only(&parsed.environment, &control, usize::MAX) {
            super::super::RealSyntaxOutcome::Prepared(graph) => graph,
            _ => panic!("definitions did not prepare"),
        };
    let syntax = Syntax::from_tree(&parsed.forms[0]);
    let meter = Meter {
        control: &control,
        used: 0,
        bound: usize::MAX,
        bits: usize::MAX,
    };
    let mut validated = false;
    let (first, first_work) = refinement::prepare_graph(
        syntax.root(),
        &parsed.environment,
        definitions.nodes.len(),
        &mut validated,
        false,
        &meter,
    )
    .unwrap();
    let (later, later_work) = refinement::prepare_graph(
        syntax.root(),
        &parsed.environment,
        definitions.nodes.len(),
        &mut validated,
        false,
        &meter,
    )
    .unwrap();
    assert!(validated);
    assert_eq!(first_work, first.nodes.len());
    assert_eq!(later_work, first_work);
    assert_eq!(
        later.nodes.len() + definitions.nodes.len(),
        first.nodes.len()
    );
    assert!(later.nodes.len() < first.nodes.len());
}

#[test]
fn separate_terms_keep_bit_overflow_and_cancellation_failures() {
    let bytes =
        format!("{DECLARATIONS}(assert (= (inc x) 1234567))(assert (positive y))(check-sat)");
    for bits in [0, 1, 3, 24, usize::MAX] {
        for used in [0, usize::MAX - 1, usize::MAX] {
            let control = CheckControl::new(&CheckLimits::default());
            let mut meter = Meter {
                control: &control,
                used,
                bound: usize::MAX,
                bits,
            };
            let _ = compare(
                bytes.as_bytes(),
                super::super::RealSyntaxLogic::QfLia,
                &[],
                &mut meter,
            );
        }
    }
    let control = CheckControl::new(&CheckLimits::default());
    let _ = control.exhaust(crate::check_control::ResourceKind::Steps);
    let mut meter = Meter {
        control: &control,
        used: 0,
        bound: usize::MAX,
        bits: usize::MAX,
    };
    assert!(compare(
        bytes.as_bytes(),
        super::super::RealSyntaxLogic::QfLia,
        &[],
        &mut meter
    )
    .is_err());
}

#[test]
#[ignore]
fn captured_refinement_preparation() {
    let path = std::env::var("INTEGER_REFINEMENT_INPUT").unwrap();
    let bytes = std::fs::read(format!("{path}.smt2")).unwrap();
    let text = std::fs::read_to_string(format!("{path}.lemmas.smt2")).unwrap();
    let summary = std::fs::read_to_string(&path).unwrap();
    let field = |name: &str| {
        summary
            .split_whitespace()
            .find_map(|field| field.strip_prefix(name))
            .unwrap()
            .parse::<usize>()
            .unwrap()
    };
    let name = summary
        .split_whitespace()
        .find_map(|field| field.strip_prefix("logic="))
        .unwrap();
    let logic = match name {
        "QfLia" => super::super::RealSyntaxLogic::QfLia,
        "QfNia" => super::super::RealSyntaxLogic::QfNia,
        "QfIdl" => super::super::RealSyntaxLogic::QfIdl,
        "QfUflia" => super::super::RealSyntaxLogic::QfUflia,
        "QfUfidl" => super::super::RealSyntaxLogic::QfUfidl,
        _ => panic!("capture is not integer refinement: {name}"),
    };
    let lemmas: Vec<_> = forms(&text)
        .into_iter()
        .map(|mut form| {
            let crate::reader::SExprKind::List(clauses) = &mut form.kind else {
                panic!("lemma group is not a list");
            };
            std::mem::take(clauses)
        })
        .collect();
    let expanded = std::env::var("SETUP_SCALE_EXPANDED").as_deref() == Ok("1");
    for _ in 0..2 {
        let control = CheckControl::new(&CheckLimits::default());
        let mut meter = Meter {
            control: &control,
            used: field("initial_work="),
            bound: field("bound="),
            bits: field("bits="),
        };
        let prepared = refinement::prepare_mode(&bytes, logic, &lemmas, &mut meter, expanded);
        let _ = std::hint::black_box(prepared);
    }
}
