use super::*;
use crate::engine::strings::stab_reader::lowered_text;
use crate::query::CheckLimits;

fn live() -> Rc<CheckControl> {
    Rc::new(CheckControl::new(&CheckLimits::default()))
}

#[test]
fn a_checked_original_length_subset_refutes_conversion_inputs() {
    let text = r#"(declare-const x String)
        (assert (> (str.len x) 3))
        (assert (= (str.len (str.substr x 0 2)) 1))
        (assert (> (str.to_int x) 255))"#;
    let lowered = lowered_text(text).unwrap();
    assert!(refute(&lowered, &live()));
    assert_eq!(decide_script(text, &live()).unwrap(), ScriptAnswer::Unsat);
    let text = r#"(declare-const x String)
        (assert (> (str.len x) 8))
        (assert (not (= (str.len (str.substr x 3 1)) 1)))
        (assert (= (str.at x 0) "0"))
        (assert (> (str.to_int x) 255))"#;
    assert!(refute(&lowered_text(text).unwrap(), &live()));
    assert_eq!(decide_script(text, &live()).unwrap(), ScriptAnswer::Unsat);
}

#[test]
fn projected_models_and_conditional_length_premises_never_refute() {
    for body in [
        r#"(assert (or (> (str.len x) 3) (= x "0")))
            (assert (= (str.len (str.substr x 0 2)) 1))"#,
        r#"(assert (not (and (> (str.len x) 3) (= x "a"))))
            (assert (= (str.len (str.substr x 0 2)) 1))"#,
        r#"(assert (> (str.len x) 3))
            (assert (= (str.len (str.substr x 0 2)) 2))"#,
    ] {
        let text = format!(r#"(declare-const x String){body}(assert (>= (str.to_int x) (- 1)))"#);
        assert!(!refute(&lowered_text(&text).unwrap(), &live()));
    }
}

#[test]
fn length_subset_binding_rejects_changed_assertions_sorts_and_sources() {
    let original = lowered_text(
        r#"(declare-const x String)(assert (> (str.len x) 3))
        (assert (= (str.len (str.substr x 0 2)) 1))(assert (> (str.to_int x) 255))"#,
    )
    .unwrap();
    let projected = select(&original, &live()).unwrap();
    assert!(bound(&original, &projected, &live()).is_some());
    let mut changed = projected.clone();
    changed.assertions.push(Form::Sym("false".into()));
    assert!(bound(&original, &changed, &live()).is_none());
    let mut changed = projected.clone();
    changed.declarations[0].sort = Form::Sym("Int".into());
    assert!(bound(&original, &changed, &live()).is_none());
    let mut changed = original.clone();
    changed.assertions.clear();
    assert!(bound(&changed, &projected, &live()).is_none());
    let mut changed = projected.clone();
    changed.originals = None;
    assert!(bound(&original, &changed, &live()).is_none());
}

#[test]
fn length_subset_obeys_private_work_and_caller_stops() {
    let text = r#"(declare-const x String)(assert (> (str.len x) 1))
        (assert (= (str.len x) 0))(assert (> (str.to_int x) 2))"#;
    let original = lowered_text(text).unwrap();
    let control = live();
    let local = Rc::new(control.within_work(1));
    assert!(!refute(&original, &local));
    assert!(control.poll().is_ok());
}

#[test]
fn length_subsets_bind_regular_language_reductions_to_the_original_source() {
    let text = r#"(declare-const R RegLan)(declare-const x String)
        (assert (= R (str.to_re "a")))(assert (str.in_re "a" R))
        (assert (> (str.len x) 3))
        (assert (= (str.len (str.substr x 0 2)) 1))
        (assert (>= (str.to_int x) (- 1)))"#;
    let source = lowered_text(text).unwrap();
    let reduced = super::super::super::reglan::reduce(&source, &live())
        .unwrap()
        .unwrap();
    let projected = select(&reduced, &live()).unwrap();
    assert!(bound(&reduced, &projected, &live()).is_some());
    assert!(refute(&reduced, &live()));
    assert_eq!(decide_script(text, &live()).unwrap(), ScriptAnswer::Unsat);

    let mut changed = reduced.clone();
    changed
        .reglan
        .as_mut()
        .unwrap()
        .values
        .insert("R".into(), Form::Sym("re.all".into()));
    assert!(bound(&changed, &projected, &live()).is_none());
    assert!(!refute(&changed, &live()));

    let satisfiable =
        lowered_text(&text.replace("(assert (> (str.len x) 3))", "(assert (= (str.len x) 1))"))
            .unwrap();
    let mut changed = reduced;
    changed.reglan.as_mut().unwrap().originals = satisfiable.originals.unwrap();
    assert!(bound(&changed, &projected, &live()).is_none());
    assert!(!refute(&changed, &live()));
}
