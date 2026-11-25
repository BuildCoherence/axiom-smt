use axiom_smt::command::execute;
use axiom_smt::query::{CheckLimits, Logic, SessionConfig};
use axiom_smt::reader::{ReadOutcome, SExpr, SExprReader};
use axiom_smt::session::{CheckStatus, ModelAccessError, Session};

fn forms(source: &str) -> Vec<SExpr> {
    let mut reader = SExprReader::new("array-model");
    reader.feed(source.as_bytes()).unwrap();
    reader.finish();
    let mut result = Vec::new();
    loop {
        match reader.next_form().unwrap() {
            ReadOutcome::Item(form) => result.push(form),
            ReadOutcome::Eof => return result,
            ReadOutcome::NeedMore => panic!("finished input"),
        }
    }
}

fn fixture() -> Session {
    let mut session = Session::try_with_config(SessionConfig {
        logic: Logic::QfAx,
        ..SessionConfig::default()
    })
    .unwrap();
    for form in forms(
        "(declare-sort I 0)(declare-sort E 0)
        (declare-fun a () (Array I E))(declare-fun b () (Array I E))
        (declare-fun unused () (Array I E))(declare-fun i () I)(declare-fun j () I)
        (declare-fun e () E)(declare-fun f () E)
        (define-sort A () (Array I E))
        (define-fun read ((x A) (y I)) E (select x y))
        (assert (distinct e f))(assert (distinct i j))
        (assert (= (select a i) e))(assert (= (select a j) f))
        (assert (= b (store a i f)))",
    ) {
        execute(&mut session, form, CheckLimits::default()).unwrap();
    }
    assert_eq!(
        session.check(&[], CheckLimits::default()),
        Ok(CheckStatus::Sat)
    );
    session
}

fn term(session: &mut Session, source: &str) -> axiom_smt::term::Term {
    axiom_smt::elaboration::elaborate(session, forms(source).remove(0))
        .unwrap()
        .term
}

#[test]
fn quoted_model_value_symbols_read_back_canonically() {
    let mut session = fixture();
    let handle = session.current_model_handle().unwrap();
    let a = term(&mut session, "a");
    let array = session
        .serialize_value(handle, session.get_value(handle, a).unwrap())
        .unwrap();
    let quoted = array.replace("as const (Array", "as |const| (|Array|");
    assert_ne!(quoted, array);
    assert_eq!(
        session.get_value_readback(handle, &forms(&quoted)[0]),
        Ok(array)
    );
    let e = term(&mut session, "e");
    let value = session
        .serialize_value(handle, session.get_value(handle, e).unwrap())
        .unwrap();
    let name = value.split_whitespace().nth(1).unwrap();
    let quoted = format!("(as |{name}| |E|)");
    assert_eq!(
        session.get_value_readback(handle, &forms(&quoted)[0]),
        Ok(value)
    );
}

#[test]
fn array_models_native_values_readback_and_lifetimes() {
    let mut session = fixture();
    let handle = session.current_model_handle().unwrap();
    let a = term(&mut session, "a");
    let b = term(&mut session, "b");
    let i = term(&mut session, "i");
    let read_a = term(&mut session, "(select a i)");
    let read_b = term(&mut session, "(select b i)");
    let e = term(&mut session, "e");
    let f = term(&mut session, "f");
    let array = session.get_value(handle, a).unwrap();
    let element = session.get_value(handle, read_a).unwrap();
    assert_eq!(element, session.get_value(handle, e).unwrap());
    assert_ne!(element, session.get_value(handle, read_b).unwrap());
    let rendered = session.serialize_value(handle, array).unwrap();
    assert!(rendered.contains("(store "), "{rendered}");
    assert!(rendered.contains("(as const (Array |I| |E|))"));
    let index = session
        .serialize_value(handle, session.get_value(handle, i).unwrap())
        .unwrap();
    let expected = session.serialize_value(handle, element).unwrap();
    let source = format!("(let ((x {rendered})) (read x {index}))");
    assert_eq!(
        session.get_value_readback(handle, &forms(&source)[0]),
        Ok(expected)
    );
    assert_eq!(
        session.get_value_readback(handle, &forms(&format!("(= {rendered} a)"))[0]),
        Ok(String::from("true"))
    );
    let fv = session
        .serialize_value(handle, session.get_value(handle, f).unwrap())
        .unwrap();
    let source = format!("(select (store {rendered} {index} {fv}) {index})");
    assert_eq!(
        session.get_value_readback(handle, &forms(&source)[0]),
        Ok(fv)
    );
    let ev = session.serialize_value(handle, element).unwrap();
    let fv = session
        .serialize_value(handle, session.get_value(handle, f).unwrap())
        .unwrap();
    let source = format!("(select (store (store {rendered} {index} {fv}) {index} {ev}) {index})");
    assert_eq!(
        session.get_value_readback(handle, &forms(&source)[0]),
        Ok(ev)
    );
    let same = term(&mut session, "(= b (store a i f))");
    assert_eq!(
        session.get_value(handle, same).unwrap().as_bool(),
        Some(true)
    );
    assert_ne!(session.get_value(handle, b).unwrap(), array);
    let model = session.serialize_model(handle).unwrap();
    for name in ["a", "b", "unused", "i", "j", "e", "f"] {
        assert_eq!(
            model.matches(&format!("(define-fun |{name}| ")).count(),
            1,
            "{model}"
        );
    }
    assert!(!model.contains("@select!"));
    assert!(!model.contains("@store!"));
    assert!(!model.contains("as-array"));
    let other = fixture();
    assert_eq!(
        other.serialize_model(handle),
        Err(ModelAccessError::ForeignModel)
    );
    session.push(1).unwrap();
    assert_eq!(
        session.serialize_model(handle),
        Err(ModelAccessError::StaleModel)
    );
    session.pop(1).unwrap();
    assert_eq!(
        session.check(&[], CheckLimits::default()),
        Ok(CheckStatus::Sat)
    );
    assert!(session
        .serialize_value(session.current_model_handle().unwrap(), array)
        .is_err());
}

#[test]
fn array_models_cli_prints_models_and_ground_values() {
    use std::io::Write;
    use std::process::{Command, Stdio};
    for (mode, query) in [
        ("--competition=model-validation", "(get-model)"),
        (
            "--competition",
            "(get-model)(get-value (a (select a i) (= (select a i) e)))",
        ),
    ] {
        let mut child = Command::new(env!("CARGO_BIN_EXE_axiom-smt"))
            .arg(mode)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .unwrap();
        let source = format!(
            "(set-option :print-success false)(set-option :produce-models true)(set-logic QF_AX)
        (declare-sort I 0)(declare-sort E 0)(declare-fun a () (Array I E))
        (declare-fun i () I)(declare-fun e () E)(assert (= (select a i) e))
        (check-sat){query}"
        );
        child
            .stdin
            .take()
            .unwrap()
            .write_all(source.as_bytes())
            .unwrap();
        let output = child.wait_with_output().unwrap();
        assert!(output.status.success(), "{output:?}");
        assert!(output.stderr.is_empty(), "{output:?}");
        let text = String::from_utf8(output.stdout).unwrap();
        assert!(text.starts_with("sat\n("), "{text}");
        assert!(
            text.contains("(define-fun |a| () (Array |I| |E|)"),
            "{text}"
        );
        assert!(text.contains("(as const (Array |I| |E|))"), "{text}");
        if mode == "--competition" {
            assert!(text.contains("((= (select a i) e) true)"), "{text}");
        }
        assert!(!text.contains("error"), "{text}");
    }
}
