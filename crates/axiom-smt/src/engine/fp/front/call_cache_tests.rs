use super::*;
use crate::query::{CancellationToken, CheckLimits};
use crate::reader::{ReadOutcome, SExprReader};

fn commands(script: &str) -> Vec<SExpr> {
    let mut reader = SExprReader::new("fp-call");
    reader.feed(script.as_bytes()).unwrap();
    reader.finish();
    let mut commands = Vec::new();
    while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
        commands.push(form);
    }
    commands
}

fn read(script: &str) -> Input {
    let commands = commands(script);
    Input::read(
        &commands.iter().collect::<Vec<_>>(),
        &CheckControl::new(&CheckLimits::default()),
    )
    .unwrap()
}

#[test]
fn checkpoint_replays_cached_conversion_requirements_into_the_new_scope() {
    let mut input = read("(define-fun f ((v Float16)) (_ BitVec 8) ((_ fp.to_ubv 8) RTZ v))");
    let control = CheckControl::new(&CheckLimits::default());
    let base = input.checkpoint();
    let assertion = commands("(assert (= (f (_ +zero 5 11)) #x00))").remove(0);
    input.command(&assertion, &control).unwrap();
    let requirements = input.blast.requirements.borrow().clone();
    assert_eq!(requirements.len(), 1);
    input.truncate(base);
    assert!(input.roots.is_empty());
    assert!(input.blast.requirements.borrow().is_empty());
    input.command(&assertion, &control).unwrap();
    assert_eq!(*input.blast.requirements.borrow(), requirements);
    let (mut session, terms) = input.blast.prepare(&control).unwrap();
    session.push(1).unwrap();
    input
        .assert_between(base, input.checkpoint(), &mut session, &terms, &control)
        .unwrap();
    assert_eq!(session.assertions().count(), 2);
    session.pop(1).unwrap();
    assert_eq!(session.assertions().count(), 0);
}

#[test]
fn completed_calls_distinguish_arguments_and_definition_identity() {
    let input = read(
        "(define-fun a ((x Bool)) Bool (not x))
         (define-fun b ((x Bool)) Bool x)
         (assert (a true)) (assert (a false)) (assert (b true))
         (assert (a true))",
    );
    let b = &input.blast;
    assert_eq!(
        input.roots,
        vec![
            b.op(Op::Not, &[b.boolean(true)]),
            b.op(Op::Not, &[b.boolean(false)]),
            b.boolean(true),
            b.op(Op::Not, &[b.boolean(true)])
        ]
    );
    assert_eq!(input.definitions["a"].completed.borrow().len(), 2);
    assert_eq!(input.definitions["b"].completed.borrow().len(), 2);
}

#[test]
fn disabled_call_cache_neither_reuses_nor_records_completed_calls() {
    let mut input = read("(define-fun a ((x Bool)) Bool (not x))");
    assert!(input.cache_calls);
    let control = CheckControl::new(&CheckLimits::default());
    let value = Value {
        sort: Sort::Bool,
        id: input.blast.boolean(false),
    };
    let cached = input.call("a", &[value], &control).unwrap().id;
    input.cache_calls = false;
    input.definitions.get_mut("a").unwrap().body = commands("false").remove(0);
    assert_eq!(input.call("a", &[value], &control).unwrap().id, value.id);
    assert_eq!(
        input
            .call(
                "a",
                &[Value {
                    sort: Sort::Bool,
                    id: input.blast.boolean(true),
                }],
                &control,
            )
            .unwrap()
            .id,
        value.id
    );
    assert_eq!(input.definitions["a"].completed.borrow().len(), 1);
    assert_eq!(
        input.definitions["a"].completed.borrow()[&vec![value]]
            .value
            .id,
        cached
    );
}

#[test]
fn completed_calls_check_arguments_recursion_and_cancellation() {
    let input = read("(define-fun a ((x Bool)) Bool (not x))");
    let control = CheckControl::new(&CheckLimits::default());
    assert_eq!(
        input.call("a", &[], &control).err().as_deref(),
        Some("function argument mismatch")
    );
    let value = Value {
        sort: Sort::Bool,
        id: input.blast.boolean(false),
    };
    input.calls.borrow_mut().insert("a".into());
    assert_eq!(
        input.call("a", &[value], &control).err().as_deref(),
        Some("recursive FP definition")
    );
    input.calls.borrow_mut().clear();
    let token = CancellationToken::new();
    let cancelled = CheckControl::new(&CheckLimits {
        cancellation: Some(token.clone()),
        ..CheckLimits::default()
    });
    token.cancel();
    assert!(input
        .call("a", &[value], &cancelled)
        .err()
        .unwrap()
        .starts_with("stopped:"));
    assert!(input.calls.borrow().is_empty());
    assert!(input.call("a", &[value], &control).is_ok());
}

#[test]
fn failed_calls_are_not_cached_and_release_recursion_state() {
    let mut input = Input::default();
    input.definitions.insert(
        "a".into(),
        Definition {
            parameters: Vec::new(),
            result: Sort::Bool,
            body: commands("(a)").remove(0),
            completed: RefCell::new(HashMap::new()),
        },
    );
    let control = CheckControl::new(&CheckLimits::default());
    assert_eq!(
        input.call("a", &[], &control).err().as_deref(),
        Some("recursive FP definition")
    );
    assert!(input.calls.borrow().is_empty());
    assert!(input.definitions["a"].completed.borrow().is_empty());
    input.definitions.get_mut("a").unwrap().body = commands("#b0").remove(0);
    assert_eq!(
        input.call("a", &[], &control).err().as_deref(),
        Some("function result mismatch")
    );
    assert!(input.calls.borrow().is_empty());
    assert!(input.definitions["a"].completed.borrow().is_empty());
}

#[test]
fn real_calls_keep_requirement_effects_and_rebound_globals() {
    let forms = commands(
        "(declare-const x Real)
         (define-fun a () Real (/ 1.0 x))
         (assert (= a a))",
    );
    let input = Input::read_reals(
        &forms.iter().collect::<Vec<_>>(),
        &CheckControl::new(&CheckLimits::default()),
    )
    .unwrap();
    assert!(input.definitions["a"].completed.borrow().is_empty());
    assert_eq!(input.blast.requirements.borrow().len(), 2);
}

#[test]
fn completed_calls_preserve_sat_and_unsat_roots() {
    for (body, expected) in [
        ("(assert (a false))", crate::session::CheckStatus::Sat),
        ("(assert (a true))", crate::session::CheckStatus::Unsat),
    ] {
        let input = read(&format!(
            "(define-fun a ((x Bool)) Bool (not x))
            (define-fun b () Bool (a true)) {body}"
        ));
        let (mut session, _) = input
            .blast
            .lower(&input.roots, &CheckControl::new(&CheckLimits::default()))
            .unwrap();
        assert_eq!(
            session.check(&[], CheckLimits::default()).unwrap(),
            expected
        );
    }
}

#[test]
fn shared_definitions_complete_with_linear_preparation_work() {
    let size = 64;
    let mut script = "(define-fun f0 () Bool true)".to_owned();
    for index in 1..=size {
        script.push_str(&format!(
            "(define-fun f{index} () Bool (and f{} f{}))",
            index - 1,
            index - 1
        ));
    }
    script.push_str(&format!("(assert f{size})"));
    let forms = commands(&script);
    let control = CheckControl::new(&CheckLimits::default()).within_work(12 * size);
    let input = Input::read(&forms.iter().collect::<Vec<_>>(), &control).unwrap();
    assert_eq!(input.roots.len(), 1);
}

#[test]
fn completed_conversion_calls_restore_definition_validation_guards() {
    for script in [
        "(define-fun f () (_ BitVec 8) ((_ fp.to_sbv 8) RTZ (_ +zero 8 24)))(assert (= f #x00))",
        "(define-fun f ((x Float32)) (_ BitVec 8) ((_ fp.to_sbv 8) RTZ x))(assert (= (f (_ +zero 8 24)) #x00))",
        "(define-fun f ((x Float32)) (_ BitVec 8) ((_ fp.to_sbv 8) RTZ x))(define-fun g () (_ BitVec 8) (f (_ +zero 8 24)))(assert (= g #x00))",
    ] {
        let forms = commands(script);
        let refs = forms.iter().collect::<Vec<_>>();
        let control = CheckControl::new(&CheckLimits::default());
        let cached = Input::read(&refs, &control).unwrap();
        let uncached = Input::read_without_call_cache(&refs, &control, false).unwrap();
        assert_eq!(*cached.blast.requirements.borrow(), *uncached.blast.requirements.borrow());
        assert_eq!(cached.blast.requirements.borrow().len(), 1);
        let (mut session, _) = cached.blast.lower(&cached.roots, &control).unwrap();
        assert_eq!(session.check(&[], CheckLimits::default()).unwrap(), crate::session::CheckStatus::Sat);
    }
    let cached =
        read("(define-fun f () (_ BitVec 8) ((_ fp.to_sbv 8) RTZ (_ NaN 8 24)))(assert (= f f))");
    assert_eq!(cached.blast.requirements.borrow().len(), 2);
    let (mut session, _) = cached
        .blast
        .lower(&cached.roots, &CheckControl::new(&CheckLimits::default()))
        .unwrap();
    assert_eq!(
        session.check(&[], CheckLimits::default()).unwrap(),
        crate::session::CheckStatus::Unsat
    );
}

#[test]
fn shared_conversion_requirements_remain_linear_in_definition_depth() {
    let mut script =
        "(define-fun f0 () (_ BitVec 8) ((_ fp.to_ubv 8) RTZ (_ +zero 8 24)))".to_owned();
    for index in 1..=32 {
        script.push_str(&format!(
            "(define-fun f{index} () (_ BitVec 8) (bvadd f{} f{}))",
            index - 1,
            index - 1
        ));
    }
    script.push_str("(assert (= f32 #x00))");
    let forms = commands(&script);
    let control = CheckControl::new(&CheckLimits::default()).within_work(4096);
    let input = Input::read(&forms.iter().collect::<Vec<_>>(), &control).unwrap();
    assert_eq!(input.blast.requirements.borrow().len(), 1);
    assert!(input.definitions.values().all(|definition| definition
        .completed
        .borrow()
        .values()
        .all(|completed| completed.requirements.len() == 1)));
}

#[test]
fn real_scripts_bind_literal_fp_definitions_before_lowering_assertions() {
    let forms = commands(
        "(declare-const x Float32)
         (declare-const y Float32)
         (define-fun converted () (_ BitVec 8) ((_ fp.to_sbv 8) RNE x))
         (assert (= x ((_ to_fp 8 24) RNE 2.5)))
         (assert (= y x))
         (assert (= converted #x02))",
    );
    let control = CheckControl::new(&CheckLimits::default());
    let input = Input::read_reals(&forms.iter().collect::<Vec<_>>(), &control).unwrap();
    let literal = input.blast.literal(0x40200000, 32);
    assert_eq!(input.constants[0].2, literal);
    assert_eq!(input.constants[1].2, literal);
    assert!(input.definitions["converted"].completed.borrow().is_empty());
    let (mut session, _) = input.blast.lower(&input.roots, &control).unwrap();
    assert_eq!(
        session.check(&[], CheckLimits::default()).unwrap(),
        crate::session::CheckStatus::Sat
    );

    let forms = commands("(declare-const x Float32)(declare-const y Float32)(assert (= x y))");
    let input = Input::read_reals(&forms.iter().collect::<Vec<_>>(), &control).unwrap();
    assert!(!input.blast.is_literal(input.constants[0].2));
    assert!(!input.blast.is_literal(input.constants[1].2));
}
