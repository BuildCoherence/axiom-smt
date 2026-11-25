use super::*;
use crate::engine::ir::{IrArena, IrKind};
use crate::query::CheckLimits;
use crate::reader::{FormReader, ReadOutcome};
use crate::term::{Context, Operator as Ground};

fn control() -> CheckControl {
    CheckControl::new(&CheckLimits::default())
}

fn script(text: &str, ufbv: bool) -> Result<(Environment, Vec<Prepared>), Failure> {
    let mut reader = FormReader::new("function.smt2");
    reader.feed(text.as_bytes()).unwrap();
    reader.finish();
    let mut environment = Environment::default();
    let mut census = driver::Census::default();
    let mut graphs = Vec::new();
    while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
        let graph = if ufbv {
            driver::command_ufbv(form, &mut environment, &mut census, &control(), usize::MAX)?
        } else {
            driver::command(form, &mut environment, &mut census, &control(), usize::MAX)?
        };
        if let Some(graph) = graph {
            graphs.push(graph);
        }
    }
    Ok((environment, graphs))
}

fn lowered(text: &str) -> (Context, IrArena, lowering::Lowered) {
    let (environment, graphs) = script(text, true).unwrap();
    let mut context = Context::new();
    let mut arena = IrArena::try_new(context.bool_sort()).unwrap();
    let lowered = lowering::lower(
        &graphs,
        &environment,
        &mut context,
        &mut arena,
        &control(),
        usize::MAX,
    )
    .unwrap();
    (context, arena, lowered)
}

#[test]
fn function_signatures_and_original_applications_lower_without_purification() {
    let (context, mut arena, lowered) = lowered(
        "(set-logic QF_UFBV)
         (declare-const x (_ BitVec 3))
         (declare-const p Bool)
         (declare-fun f (Bool (_ BitVec 3)) (_ BitVec 5))
         (declare-fun q ((_ BitVec 5)) Bool)
         (declare-fun unused ((_ BitVec 123)) Bool)
         (assert (q (f p (bvadd x #b001))))",
    );
    assert_eq!(lowered.functions.len(), 3);
    assert_eq!(lowered.variables.len(), 2);
    let f = &lowered.functions[0];
    assert_eq!(f.name, "f");
    assert_eq!(f.argument_sorts, [Sort::Bool, Sort::bits(3).unwrap()]);
    assert_eq!(f.result, Sort::bits(5).unwrap());
    assert_eq!(
        context.declaration(f.declaration).unwrap().arguments.len(),
        2
    );
    let unused = &lowered.functions[2];
    assert_eq!(unused.name, "unused");
    assert_eq!(unused.argument_sorts, [Sort::bits(123).unwrap()]);
    assert_eq!(unused.result, Sort::Bool);
    assert_eq!(
        context.declaration(unused.declaration).unwrap().name,
        "unused"
    );
    let root = arena.view(lowered.roots[0]).unwrap();
    assert_eq!(
        root.kind,
        IrKind::Ground(Ground::Apply(lowered.functions[1].declaration))
    );
    let call = root.arguments().next().unwrap();
    assert_eq!(
        arena.view(call).unwrap().kind,
        IrKind::Ground(Ground::Apply(f.declaration))
    );
    assert_eq!(arena.bv_width(call).unwrap().get(), 5);
    assert!(arena.freeze_bv_problem(&lowered.roots).is_err());
}

#[test]
fn definition_expansion_and_lets_share_the_original_function_application() {
    let (_, arena, lowered) = lowered(
        "(set-logic QF_UFBV)
         (declare-const x (_ BitVec 3))
         (declare-fun f ((_ BitVec 3)) (_ BitVec 4))
         (define-fun h ((p (_ BitVec 3))) (_ BitVec 4) (f (bvadd p #b001)))
         (assert (let ((a x)) (= (h a) (f (bvadd x #b001)))))",
    );
    let root = arena.view(lowered.roots[0]).unwrap();
    let arguments: Vec<_> = root.arguments().collect();
    assert_eq!(arguments.len(), 2);
    assert_eq!(arguments[0], arguments[1]);
    assert_eq!(
        arena.view(arguments[0]).unwrap().kind,
        IrKind::Ground(Ground::Apply(lowered.functions[0].declaration))
    );
    assert_eq!(lowered.functions.len(), 1);
}

#[test]
fn function_preparation_checks_arity_and_argument_sorts() {
    let declarations = "(set-logic QF_UFBV)(declare-fun f (Bool (_ BitVec 3)) Bool)";
    for application in ["(f true)", "(f true #b000 #b000)", "f"] {
        let error = script(&format!("{declarations}(assert {application})"), true).unwrap_err();
        assert!(matches!(
            error,
            Failure::Invalid(Error {
                kind: ErrorKind::Arity { .. },
                ..
            })
        ));
    }
    for (application, expected) in [
        (
            "(f #b0 #b000)",
            ErrorKind::SortMismatch {
                expected: ExpectedSort::Exact(Sort::Bool),
                found: Sort::bits(1).unwrap(),
            },
        ),
        (
            "(f true #b00)",
            ErrorKind::WidthMismatch {
                expected: 3,
                found: 2,
            },
        ),
    ] {
        let error = script(&format!("{declarations}(assert {application})"), true).unwrap_err();
        let Failure::Invalid(error) = error else {
            panic!("typed input error")
        };
        assert_eq!(error.kind, expected);
    }
}

#[test]
fn functions_and_other_bindings_share_one_namespace() {
    for text in [
        "(declare-fun f (Bool) Bool)(declare-const f Bool)",
        "(declare-const f Bool)(declare-fun f (Bool) Bool)",
        "(declare-fun f (Bool) Bool)(define-fun f () Bool true)",
        "(define-fun f () Bool true)(declare-fun f (Bool) Bool)",
    ] {
        assert!(matches!(
            script(text, true),
            Err(Failure::Invalid(Error {
                kind: ErrorKind::DuplicateBinding(_),
                ..
            }))
        ));
    }
}

#[test]
fn bv_reader_and_bv_logic_keep_positive_functions_refused() {
    for (text, ufbv) in [
        ("(set-logic QF_BV)(declare-fun f (Bool) Bool)", false),
        ("(set-logic QF_BV)(declare-fun f (Bool) Bool)", true),
        ("(set-logic QF_UFBV)", false),
    ] {
        assert!(matches!(
            script(text, ufbv),
            Err(Failure::Invalid(Error {
                kind: ErrorKind::OutsideLogic { .. },
                ..
            }))
        ));
    }
    script("(set-logic QF_BV)(declare-fun x () (_ BitVec 129))", true).unwrap();
}

#[test]
fn array_forms_receive_the_canonical_array_refusal() {
    for text in [
        "(declare-const a (Array (_ BitVec 3) (_ BitVec 5)))",
        "(declare-fun f ((Array Bool Bool)) Bool)",
        "(assert (= (select a #b000) #b0))",
        "(assert (= (store a #b000 #b0) a))",
        "(assert (= ((as const (Array Bool Bool)) true) a))",
        "(set-logic QF_ABV)",
        "(set-logic QF_AUFBV)",
        "(set-logic QF_AX)",
    ] {
        for ufbv in [false, true] {
            let error = script(text, ufbv).unwrap_err();
            assert!(
                matches!(error, Failure::Invalid(Error {
                kind: ErrorKind::OutsideLogic { form }, ..
            }) if form == "Array"),
                "{text}"
            );
        }
    }
}

#[test]
fn scalar_array_operator_names_resolve_to_registered_bindings() {
    for name in ["select", "|select|", "store", "|store|"] {
        let text = format!("(set-logic QF_UFBV)(declare-fun {name} ((_ BitVec 2)) (_ BitVec 2))(assert (= ({name} #b01) #b10))");
        let (_, arena, lowered) = lowered(&text);
        assert_eq!(lowered.functions.len(), 1);
        let root = arena.view(lowered.roots[0]).unwrap();
        let call = root.arguments().next().unwrap();
        assert_eq!(
            arena.view(call).unwrap().kind,
            IrKind::Ground(Ground::Apply(lowered.functions[0].declaration))
        );
    }
    for name in ["select", "store"] {
        let text = format!("(set-logic QF_BV)(define-fun {name} ((x (_ BitVec 2))) (_ BitVec 2) (bvnot x))(assert (= ({name} #b01) #b10))");
        script(&text, false).unwrap();
        let (_, _, lowered) = lowered(&text);
        assert!(lowered.functions.is_empty());
    }
    for declaration in [
        "(declare-fun select (Bool) Bool)",
        "(define-fun select ((x Bool)) Bool x)",
    ] {
        let text = format!(
            "(set-logic QF_UFBV){declaration}(assert (let ((select true)) (select false)))"
        );
        assert!(matches!(script(&text, true), Err(Failure::Invalid(Error {
            kind: ErrorKind::OutsideLogic { form }, ..
        })) if form == "application of bound variable select"));
    }
}

#[test]
fn printer_retains_function_calls_and_avoids_their_names() {
    let (environment, graphs) = script(
        "(set-logic QF_UFBV)
         (declare-fun |_prepared function| (Bool) Bool)
         (define-fun h ((p Bool)) Bool (|_prepared function| p))
         (assert (h true))",
        true,
    )
    .unwrap();
    let printed = printer::print(&graphs[0], &environment, &control(), usize::MAX).unwrap();
    assert!(printed.contains("(|_prepared function| |_prepared_"));
    let mut reader = FormReader::new("printed.smt2");
    reader.feed(printed.as_bytes()).unwrap();
    reader.finish();
    let ReadOutcome::Item(form) = reader.next_form().unwrap() else {
        panic!("term")
    };
    let round_trip = prepare(form, &environment, &control(), usize::MAX).unwrap();
    assert_eq!(round_trip.nodes[round_trip.root].sort, Sort::Bool);
    assert!(round_trip
        .nodes
        .iter()
        .any(|node| matches!(node.kind, Kind::Function { .. })));
}
