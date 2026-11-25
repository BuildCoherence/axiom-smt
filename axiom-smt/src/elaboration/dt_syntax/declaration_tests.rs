use super::*;
use crate::query::CheckLimits;
use crate::reader::{FormReader, ReadOutcome};

/// Runs one command on `environment`; the result and the census it left, printed.
fn run(
    text: &str,
    environment: &mut Environment,
    logic: &mut Logic,
) -> (Result<Option<Prepared>, Failure>, String) {
    let mut reader = FormReader::new("declaration.smt2");
    reader.feed(text.as_bytes()).unwrap();
    reader.finish();
    let ReadOutcome::Item(form) = reader.next_form().unwrap() else {
        panic!("declaration form")
    };
    let mut census = driver::Census::default();
    let control = CheckControl::new(&CheckLimits::default());
    let result = driver::command(form, environment, logic, &mut census, &control, usize::MAX);
    (result, format!("{census:?}"))
}

#[test]
fn malformed_datatype_declarations_fail_before_any_state_mutation() {
    let (environment, _, _) = driver::source(
        "(declare-datatype D ((a) (b (left Bool) (right D))))(declare-const x D)\
         (declare-datatypes ((List 1)) ((par (T) ((nil) (cons (head T) (tail (List T)))))))",
    )
    .unwrap();
    let malformed = [
        "(declare-datatype G ((g) (g)))",
        "(declare-datatype G ((g (f Bool) (f Bool))))",
        "(declare-datatype G ((x)))",
        "(declare-datatype G ((g (left Bool))))",
        "(declare-datatype D ((g)))",
        "(declare-datatype G ((g (f G))))",
        "(declare-datatype G ((g (f Missing))))",
        "(declare-datatype G ((g (f List))))",
        "(declare-datatype G ((g (f (D Bool)))))",
        "(declare-datatypes ((G 0)(G 0)) (((g)) ((h))))",
        "(declare-datatypes ((G 0)(H 0)) (((g))))",
        "(declare-datatypes ((G 0)(H 0)) (((g)) ((h (f Missing)))))",
        "(declare-datatypes ((G 0)(H 0)) (((g (f H))) ((h (e G)))))",
        "(declare-datatypes ((G 2)) ((par (T T) ((g (f T))))))",
        "(declare-datatypes ((G 1)) ((par (G) ((g)))))",
        "(declare-datatypes ((G 1)) ((par (T U) ((g)))))",
        "(declare-datatypes ((G 1)) (((g))))",
        "(declare-datatypes ((G 1)(H 0)) ((par (T) ((g (f T)))) ((h (e (G H Bool))))))",
    ];
    for text in malformed {
        let mut after = environment.clone();
        let mut logic = Logic::UfDt;
        let (result, census) = run(text, &mut after, &mut logic);
        assert!(
            matches!(result, Err(Failure::Invalid(_))),
            "{text}: {result:?}"
        );
        assert_eq!(after, environment, "{text}");
        assert_eq!(logic, Logic::UfDt, "{text}");
        assert_eq!(census, format!("{:?}", driver::Census::default()), "{text}");
    }
    let mut after = environment.clone();
    let (result, _) = run(
        "(declare-datatypes ((G 0)(H 0)) (((g) (gh (f H))) ((h (e G)))))",
        &mut after,
        &mut Logic::UfDt,
    );
    assert!(result.is_ok(), "{result:?}");
    assert_ne!(after, environment);
}
