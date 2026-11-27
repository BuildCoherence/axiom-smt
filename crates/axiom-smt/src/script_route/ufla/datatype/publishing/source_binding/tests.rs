use super::*;
use crate::query::{CheckLimits, Logic, SessionConfig};
use crate::session::Session;

fn input(body: &str) -> (Original, QuerySnapshot) {
    let commands = super::super::parse(&format!(
        "(declare-sort S 0)(declare-const s S)
         (declare-fun memory (S) (Array (_ BitVec 2) (_ BitVec 3)))
         (declare-fun other (S) (Array (_ BitVec 2) (_ BitVec 3))) {body}"
    ))
    .unwrap();
    let mut session = Session::try_with_config(SessionConfig {
        logic: Logic::QfAufbv,
        ..SessionConfig::default()
    })
    .unwrap();
    for command in &commands {
        crate::command::execute(&mut session, command.clone(), CheckLimits::default()).unwrap();
    }
    let source = session.prepare_query(&[], CheckLimits::default()).unwrap();
    let refs = commands.iter().collect::<Vec<_>>();
    let original =
        Original::read_native(&refs, &CheckControl::new(&CheckLimits::default())).unwrap();
    (original, source)
}

#[test]
fn original_arrays_bind_to_independently_elaborated_sources() {
    for body in [
        "(assert (= (select (store (memory s) #b01 #b101) #b01) #b101))",
        "(assert (= (memory s) (ite true (other s) (memory s))))",
        "(assert (distinct s s))",
        "(assert (= ((_ extract 1 0) #b101) #b01))",
        "(assert (= ((_ extract 2 0) #b101) #b101))",
        "(assert (= ((_ repeat 2) #b1) #b11))",
        "(assert (= ((_ zero_extend 1) #b1) #b01))",
        "(assert (= ((_ sign_extend 1) #b1) #b11))",
        "(assert (= ((_ rotate_left 1) #b01) #b10))",
        "(assert (= ((_ rotate_right 1) #b01) #b10))",
        "(assert (and true false true))",
        "(assert (or true false true))",
        "(assert (xor true false true))",
        "(assert (=> true false true false))",
        "(assert (= #b01 #b10 #b11 #b00))",
        "(assert (= (concat #b1 #b0 #b1) #b101))",
        "(assert (= (bvand #b01 #b10 #b11) #b00))",
        "(assert (= (bvor #b01 #b10 #b11) #b11))",
        "(assert (= (bvxor #b01 #b10 #b11) #b00))",
        "(assert (= (bvadd #b01 #b10 #b11) #b10))",
        "(assert (= (bvmul #b01 #b10 #b11) #b10))",
    ] {
        let (original, source) = input(body);
        check(
            &original,
            &source,
            &CheckControl::new(&CheckLimits::default()),
        )
        .unwrap_or_else(|error| panic!("{body}: {error}"));
    }
}

#[test]
fn source_binding_rejects_changed_declarations_operators_operands_and_literals() {
    let body = "(assert (= (select (store (memory s) #b01 #b101) #b10) #b111))";
    let (_, source) = input(body);
    for changed in [
        body.replace("memory s", "other s"),
        body.replace("#b01", "#b00"),
        body.replace("#b101", "#b100"),
        body.replace("#b10)", "#b11)"),
        body.replace("#b111", "#b110"),
        body.replace("(= ", "(distinct "),
    ] {
        let (original, _) = input(&changed);
        assert!(
            check(
                &original,
                &source,
                &CheckControl::new(&CheckLimits::default())
            )
            .is_err(),
            "{changed}"
        );
    }
}

#[test]
fn source_binding_rejects_changed_array_roles_widths_and_root_occurrences() {
    let body = "(assert (= (select (store (memory s) #b01 #b101) #b01) #b101))(assert false)";
    let control = CheckControl::new(&CheckLimits::default());
    let (mut original, source) = input(body);
    let select = *original
        .forms
        .iter()
        .find(|(_, form)| matches!(form, Form::Numeric(head) if head == "select"))
        .unwrap()
        .0;
    original.forms.insert(select, Form::Numeric("store".into()));
    assert!(check(&original, &source, &control).is_err());
    let (mut original, _) = input(body);
    let array = *original
        .types
        .iter()
        .find(|(_, ty)| matches!(ty, Ty::Array(..)))
        .unwrap()
        .0;
    original.types.insert(array, Ty::Array(3, 2));
    assert!(check(&original, &source, &control).is_err());
    let (mut original, _) = input(body);
    original.input.assertions.reverse();
    assert!(check(&original, &source, &control).is_err());
    let (mut original, _) = input(body);
    original.input.assertions.pop();
    assert!(check(&original, &source, &control).is_err());
    let (mut original, _) = input(body);
    original.input.assertions[1] = original.input.assertions[0];
    assert!(check(&original, &source, &control).is_err());
}

#[test]
fn source_binding_rejects_changed_indexed_operations_and_cancellation() {
    let (mut original, source) = input("(assert (= ((_ extract 1 0) #b101) #b01))");
    let operation = *original
        .forms
        .iter()
        .find(|(_, form)| matches!(form, Form::Numeric(head) if head.starts_with("(_ extract")))
        .unwrap()
        .0;
    original
        .forms
        .insert(operation, Form::Numeric("(_ extract 2 1)".into()));
    assert!(check(
        &original,
        &source,
        &CheckControl::new(&CheckLimits::default())
    )
    .is_err());
    let (original, source) = input("(assert false)");
    let cancellation = crate::query::CancellationToken::new();
    cancellation.cancel();
    let control = CheckControl::new(&CheckLimits {
        cancellation: Some(cancellation),
        timeout: None,
    });
    assert!(check(&original, &source, &control).is_err());
}

#[test]
fn native_state_refutation_rejects_another_original_query() {
    let (_, source) = input("(assert true)");
    let commands =
        super::super::parse("(declare-sort S 0)(declare-const s S)(assert false)").unwrap();
    let refs = commands.iter().collect::<Vec<_>>();
    let control = std::rc::Rc::new(CheckControl::new(&CheckLimits::default()));
    assert!(super::super::native_unsat(&refs, &source, &control).is_none());
}

#[test]
fn source_binding_rejects_numeric_metadata_on_another_operator() {
    let (mut original, source) = input(
        "(declare-const x (_ BitVec 2))(declare-const y (_ BitVec 2))
         (assert (bvult x y))(assert (distinct x y))",
    );
    let arguments: Vec<_> = original
        .input
        .context
        .term(original.input.assertions[0])
        .unwrap()
        .arguments()
        .collect();
    let equality = original
        .input
        .context
        .equal(arguments[0], arguments[1])
        .unwrap();
    original.input.assertions[0] = equality;
    original
        .forms
        .insert(equality, Form::Numeric("bvult".into()));
    assert!(check(
        &original,
        &source,
        &CheckControl::new(&CheckLimits::default())
    )
    .is_err());
}

#[test]
fn source_binding_rejects_datatype_metadata_on_uninterpreted_functions() {
    let (mut original, source) =
        input("(declare-fun c ((_ BitVec 1)) S)(assert (= (c #b0) (c #b1)))");
    let sort = original.sorts[&Ty::Named("S".into())];
    let field = original.sorts[&Ty::BitVec(1)];
    let tester = original
        .input
        .context
        .declare("is-c", &[sort], original.input.context.bool_sort())
        .unwrap();
    let selector = original
        .input
        .context
        .declare("field", &[sort], field)
        .unwrap();
    original
        .input
        .signature
        .sorts
        .push(crate::engine::datatype::signature::DatatypeSort {
            sort,
            constructors: vec![crate::engine::datatype::signature::Constructor {
                declaration: original.symbols["c"],
                tester,
                selectors: vec![selector],
                fields: vec![field],
                finite: false,
            }],
            finite: false,
        });
    let control = CheckControl::new(&CheckLimits::default());
    assert!(check(&original, &source, &control).is_err());
    original.input.signature.sorts.clear();
    original
        .input
        .declared
        .push(crate::engine::datatype::signature::DeclaredSort {
            sort,
            constructors: vec![crate::engine::datatype::signature::DeclaredConstructor {
                name: "c".into(),
                fields: 1,
            }],
        });
    assert!(check(&original, &source, &control).is_err());
}

#[test]
fn source_binding_requires_an_unconditional_source_query() {
    let (original, _) = input("(assert false)");
    let mut session = Session::try_with_config(SessionConfig {
        logic: Logic::QfAufbv,
        ..SessionConfig::default()
    })
    .unwrap();
    let declaration = session.declare("guard", &[], session.bool_sort()).unwrap();
    let guard = session.apply(declaration, &[]).unwrap();
    let source = session
        .prepare_query(&[guard], CheckLimits::default())
        .unwrap();
    assert!(check(
        &original,
        &source,
        &CheckControl::new(&CheckLimits::default())
    )
    .is_err());
}
