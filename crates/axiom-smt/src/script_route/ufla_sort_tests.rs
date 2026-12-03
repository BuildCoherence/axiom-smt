use super::*;
use crate::query::CheckLimits;
use crate::reader::{FormReader, ReadOutcome, SExpr};

fn forms(source: &str) -> Vec<SExpr> {
    let mut reader = FormReader::new("sort aliases");
    reader.feed(source.as_bytes()).unwrap();
    reader.finish();
    let mut forms = Vec::new();
    while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
        forms.push(form.to_sexpr());
    }
    forms
}

fn read(source: &str) -> Result<term::Script, String> {
    term::read(&forms(source).iter().collect::<Vec<_>>(), false)
}

fn command(driver: &mut Driver, source: &str) -> Result<(), String> {
    let mut reader = FormReader::new("sort alias command");
    reader.feed(source.as_bytes()).unwrap();
    reader.finish();
    let ReadOutcome::Item(form) = reader.next_form().unwrap() else {
        panic!("one command");
    };
    driver.command(form, &CheckControl::new(&CheckLimits::default()))
}

#[test]
fn sort_aliases_expand_in_declarations_and_definitions() {
    let script = read(
        "(define-sort Index () Int)(define-sort Count () Index)\
         (define-sort Vector () (Array Count Index))\
         (declare-const x Count)(declare-fun a () Vector)(declare-fun f (Count) Index)\
         (define-fun next ((n Count)) Index (+ n 1))(define-fun zero () Count 0)\
         (assert (= (f (next zero)) (select a x)))",
    )
    .unwrap();
    assert_eq!(script.constants[0], ("x".into(), term::Sort::Int));
    assert_eq!(script.constants[1].1.text(), "(Array Int Int)");
    assert_eq!(script.functions["f"].arguments, [term::Sort::Int]);
    assert_eq!(script.functions["f"].result, term::Sort::Int);
    assert_eq!(script.roots.len(), 1);
}

#[test]
fn sort_aliases_substitute_parameters_simultaneously_without_capture() {
    let script = read(
        "(define-sort Pair (I E) (Array I E))\
         (define-sort Flip (E I) (Pair I E))\
         (define-sort Identity (T) T)\
         (define-sort Nested (E) (Flip (Identity E) Int))\
         (define-sort Ground () Int)(define-sort Capture (Int) (Pair Ground Int))\
         (declare-const a (Nested (Pair Int Int)))\
         (declare-const b (Capture (Array Int Int)))\
         (declare-const x (Identity Int))",
    )
    .unwrap();
    assert_eq!(script.constants[0].1.text(), "(Array Int (Array Int Int))");
    assert_eq!(script.constants[1].1, script.constants[0].1);
    assert_eq!(script.constants[2].1, term::Sort::Int);
}

#[test]
fn sort_aliases_keep_parameter_positions_and_clear_the_definition_context() {
    let script = read(
        "(define-sort Choose (A B C) C)(define-sort IntArray (Int) (Array Int Int))\
         (declare-const x (Choose Bool (Array Int Int) Int))\
         (declare-const a (IntArray Int))(declare-const ordinary Int)\
         (assert (= x (select a ordinary)))",
    )
    .unwrap();
    assert_eq!(script.constants[0].1, term::Sort::Int);
    assert_eq!(script.constants[1].1.text(), "(Array Int Int)");
    assert_eq!(script.constants[2].1, term::Sort::Int);
    assert!(read("(define-sort Choose (A B A) B)").is_err());
}

#[test]
fn sort_aliases_keep_builtin_reading_and_alias_resolution_separate() {
    let aliases = sort::Aliases::default();
    for (source, real) in [
        ("Bool", false),
        ("Int", false),
        ("(Array Int Int)", false),
        ("(Array Int (Array Int Int))", false),
        ("(Array Int Bool)", false),
        ("Bool", true),
        ("Real", true),
    ] {
        let command = forms(&format!("(declare-const x {source})"));
        let expression = &term::list(&command[0]).unwrap()[2];
        let builtin = term::sort_of(expression, real).unwrap();
        assert_eq!(builtin.text(), source);
        assert_eq!(aliases.sort(expression, real).unwrap(), builtin);
    }
    for (source, real) in [
        ("Missing", false),
        ("Real", false),
        ("Int", true),
        ("(Other Int Int)", false),
        ("(Array Bool Int)", false),
        ("(Array Int)", false),
        ("(Array Int Int Bool)", false),
    ] {
        let command = forms(&format!("(declare-const x {source})"));
        let expression = &term::list(&command[0]).unwrap()[2];
        assert!(term::sort_of(expression, real).is_err(), "{source}");
        assert!(aliases.sort(expression, real).is_err(), "{source}");
    }
    let commands = forms(
        "(define-sort Identity (T) T)(declare-const x (Identity Int))\
         (declare-const a (Array (Identity Int) (Identity Int)))",
    );
    let mut aliases = sort::Aliases::default();
    aliases
        .define(term::list(&commands[0]).unwrap(), false)
        .unwrap();
    let expression = &term::list(&commands[1]).unwrap()[2];
    assert_eq!(aliases.sort(expression, false).unwrap(), term::Sort::Int);
    assert!(term::sort_of(expression, false).is_err());
    let expression = &term::list(&commands[2]).unwrap()[2];
    assert_eq!(
        aliases.sort(expression, false).unwrap().text(),
        "(Array Int Int)"
    );
    assert!(term::sort_of(expression, false).is_err());
}

#[test]
fn sort_aliases_keep_sort_admission_and_arity_checks() {
    for source in [
        "(define-sort Identity (T) T)(declare-const x Identity)",
        "(define-sort Identity (T) T)(declare-const x (Identity Int Int))",
        "(define-sort Identity (T) T)(declare-const x (Identity))",
        "(define-sort Ignore (T) Int)(declare-const x (Ignore Missing))",
        "(define-sort Vector (T) (Array Int T))(declare-const a (Vector Real))",
        "(define-sort Pair (I E) (Array I E))(declare-const a (Pair Bool Int))",
        "(define-sort Vector (T) (Array Int T))\
         (declare-const a (Vector (Vector (Vector Int))))",
        "(define-sort Number () Int)(declare-const x (Number Int))",
        "(declare-const x Missing)",
    ] {
        assert!(read(source).is_err(), "{source}");
    }
}

#[test]
fn sort_aliases_refuse_invalid_definitions_without_reserving_names() {
    for source in [
        "(define-sort Fresh ())",
        "(define-sort 1 () Int)",
        "(define-sort _ () Int)",
        "(define-sort .private () Int)",
        "(define-sort @private () Int)",
        "(define-sort Fresh T Int)",
        "(define-sort Fresh (1) Int)",
        "(define-sort Fresh (T T) T)",
        "(define-sort Fresh () Missing)",
        "(define-sort Fresh () Fresh)",
        "(define-sort Fresh (T) Missing)",
        "(define-sort Fresh (T) (T Int))",
        "(define-sort Fresh () ())",
        "(define-sort Fresh () ((Array) Int Int))",
        "(define-sort Fresh () (Array Int))",
        "(define-sort Fresh () (Array Int Real))",
        "(define-sort Fresh () Real)",
    ] {
        let mut driver = Driver::new("QF_AUFLIA").unwrap();
        assert!(command(&mut driver, source).is_err(), "{source}");
        command(&mut driver, "(define-sort Fresh () Int)").unwrap();
        command(&mut driver, "(declare-const x Fresh)").unwrap();
        let result = driver.check(Rc::new(CheckControl::new(&CheckLimits::default())));
        assert_eq!(result, Ok(Decision::Sat), "{source}: {:?}", driver.reason());
    }
}

#[test]
fn sort_aliases_reject_live_redefinitions_and_keep_the_current_model() {
    let mut driver = Driver::new("QF_UFLIA").unwrap();
    command(&mut driver, "(define-sort Count () Int)").unwrap();
    command(&mut driver, "(declare-const x Count)").unwrap();
    let control = Rc::new(CheckControl::new(&CheckLimits::default()));
    assert_eq!(driver.check(control.clone()), Ok(Decision::Sat));
    let before = driver.model(&control).unwrap();
    for name in ["Count", "Bool", "Int", "Real", "Array"] {
        assert!(command(&mut driver, &format!("(define-sort {name} () Int)")).is_err());
        assert_eq!(driver.model(&control).unwrap(), before);
    }
    driver.push(Some(1)).unwrap().unwrap();
    assert!(command(&mut driver, "(define-sort Count () Bool)").is_err());
}

#[test]
fn sort_aliases_follow_push_pop_and_allow_reuse() {
    let mut driver = Driver::new("QF_AUFLIA").unwrap();
    command(&mut driver, "(define-sort Base () Int)").unwrap();
    driver.push(Some(2)).unwrap().unwrap();
    command(&mut driver, "(define-sort Local () (Array Base Base))").unwrap();
    command(&mut driver, "(define-sort Nested () Local)").unwrap();
    command(&mut driver, "(declare-const a Nested)").unwrap();
    let control = Rc::new(CheckControl::new(&CheckLimits::default()));
    assert_eq!(driver.check(control.clone()), Ok(Decision::Sat));
    assert!(driver.model(&control).unwrap().contains("(Array Int Int)"));
    driver.pop(Some(2)).unwrap().unwrap();
    assert!(command(&mut driver, "(define-sort Gone () Local)").is_err());
    assert!(command(&mut driver, "(define-sort Gone () Nested)").is_err());
    command(&mut driver, "(define-sort Local () Base)").unwrap();
    command(&mut driver, "(declare-const x Local)").unwrap();
    assert_eq!(driver.check(control), Ok(Decision::Sat));
}

#[test]
fn sort_aliases_print_expanded_models_in_both_arithmetic_families() {
    for (logic, number, value) in [("QF_UFLIA", "Int", "3"), ("QF_UFLRA", "Real", "3.0")] {
        let source = format!(
            "(define-sort |Number Alias| () {number})(define-sort Identity (T) T)\
             (define-sort Flag () Bool)(declare-const x (Identity |Number Alias|))\
             (declare-fun f (|Number Alias|) |Number Alias|)\
             (define-fun id ((n |Number Alias|)) |Number Alias| n)\
             (declare-const p Flag)(assert p)(assert (= x {value}))(assert (= (f (id x)) x))"
        );
        let (decision, driver) = tests::decide(logic, &source);
        assert_eq!(decision, Decision::Sat, "{:?}", driver.reason());
        let control = CheckControl::new(&CheckLimits::default());
        let printed = driver.model(&control).unwrap();
        assert!(
            printed.contains(&format!("(define-fun |x| () {number}")),
            "{printed}"
        );
        assert!(printed.contains("(define-fun |p| () Bool"), "{printed}");
        assert!(!printed.contains("Alias"), "{printed}");
        assert_eq!(
            driver.model.as_ref().unwrap().1[0],
            ("x".into(), value.into())
        );
    }
}

#[test]
fn declared_sorts_stay_unused_in_both_arithmetic_families() {
    for logic in ["QF_UFLIA", "QF_UFLRA", "QF_AUFLIA", "QF_ALIA", "QF_UFIDL"] {
        let number = if logic == "QF_UFLRA" { "Real" } else { "Int" };
        let (decision, driver) = tests::decide(
            logic,
            &format!("(declare-sort U 0)(declare-sort |Other Sort| 0)(declare-const x {number})(assert (= x 0))"),
        );
        assert_eq!(decision, Decision::Sat, "{logic}: {:?}", driver.reason());
        let control = CheckControl::new(&CheckLimits::default());
        let model = driver.model(&control).unwrap();
        assert!(!model.contains("Other Sort"), "{model}");
        assert!(!model.contains("|U|"), "{model}");
    }
}

#[test]
fn declared_sorts_support_scalar_signatures_definitions_and_aliases() {
    for source in [
        "(declare-const x U)",
        "(declare-fun f (U) Int)",
        "(declare-fun f (Int) U)",
        "(define-fun f ((x U)) Int 0)",
        "(define-sort Alias () U)",
        "(define-sort Alias () U)(define-sort Other () Alias)",
    ] {
        let (decision, driver) = tests::decide("QF_UFLIA", &format!("(declare-sort U 0){source}"));
        assert_eq!(decision, Decision::Sat, "{source}: {:?}", driver.reason());
        assert!(driver.has_model());
        assert_eq!(driver.unsat_level(), None);
    }
}

#[test]
fn unsupported_declared_sort_shapes_keep_the_original_refusal() {
    for source in [
        "(declare-const a (Array U Int))",
        "(declare-const a (Array Int U))",
        "(define-fun f () U 0)",
        "(define-sort Alias (T) U)",
        "(define-sort Ignore (T) Int)(define-sort Alias () (Ignore U))",
        "(define-sort Alias (T) (Array Int U))",
        "(define-sort Alias () (Array U Int))",
    ] {
        let (decision, driver) = tests::decide("QF_UFLIA", &format!("(declare-sort U 0){source}"));
        assert_eq!(decision, Decision::Unknown, "{source}");
        assert_eq!(driver.reason(), Some("not read: sort U"), "{source}");
        assert!(!driver.has_model());
        assert_eq!(driver.unsat_level(), None);
    }
}

#[test]
fn declared_sorts_refuse_invalid_declarations_without_reserving_names() {
    for source in [
        "(declare-sort Fresh)",
        "(declare-sort Fresh 0 extra)",
        "(declare-sort 1 0)",
        "(declare-sort _ 0)",
        "(declare-sort .private 0)",
        "(declare-sort @private 0)",
        "(declare-sort Fresh 1)",
        "(declare-sort Fresh -1)",
        "(declare-sort Fresh 0.0)",
        "(declare-sort Fresh |0|)",
        "(declare-sort Fresh ())",
    ] {
        let mut driver = Driver::new("QF_UFLIA").unwrap();
        command(&mut driver, "(declare-const x Int)").unwrap();
        let control = Rc::new(CheckControl::new(&CheckLimits::default()));
        assert_eq!(driver.check(control.clone()), Ok(Decision::Sat));
        let before = driver.model(&control).unwrap();
        assert!(command(&mut driver, source).is_err(), "{source}");
        assert_eq!(driver.model(&control).unwrap(), before, "{source}");
        command(&mut driver, "(declare-sort Fresh 0)").unwrap();
        assert_eq!(driver.check(control), Ok(Decision::Sat));
    }
}

#[test]
fn declared_sorts_share_only_the_sort_namespace_and_follow_scopes() {
    let mut driver = Driver::new("QF_UFLIA").unwrap();
    command(&mut driver, "(declare-sort U 0)").unwrap();
    command(&mut driver, "(define-sort Count () Int)").unwrap();
    command(&mut driver, "(declare-const U Count)").unwrap();
    command(&mut driver, "(define-fun Count () Int U)").unwrap();
    command(&mut driver, "(assert (! (= U Count) :named CountLabel))").unwrap();
    command(&mut driver, "(define-sort CountLabel () Int)").unwrap();
    let control = Rc::new(CheckControl::new(&CheckLimits::default()));
    assert_eq!(driver.check(control.clone()), Ok(Decision::Sat));
    let before = driver.model(&control).unwrap();
    for source in [
        "(declare-sort U 0)",
        "(define-sort U () Int)",
        "(declare-sort Count 0)",
        "(declare-sort Bool 0)",
        "(declare-sort Int 0)",
        "(declare-sort Real 0)",
        "(declare-sort Array 0)",
    ] {
        assert!(command(&mut driver, source).is_err(), "{source}");
        assert_eq!(driver.model(&control).unwrap(), before);
    }
    driver.push(Some(1)).unwrap().unwrap();
    command(&mut driver, "(declare-sort Local 0)").unwrap();
    assert_eq!(driver.check(control.clone()), Ok(Decision::Sat));
    command(&mut driver, "(declare-const local Local)").unwrap();
    assert_eq!(driver.check(control.clone()), Ok(Decision::Sat));
    driver.pop(Some(1)).unwrap().unwrap();
    command(&mut driver, "(define-sort Local () Int)").unwrap();
    command(&mut driver, "(declare-const local Local)").unwrap();
    driver.push(Some(1)).unwrap().unwrap();
    command(&mut driver, "(define-sort Temporary () Int)").unwrap();
    driver.pop(Some(1)).unwrap().unwrap();
    command(&mut driver, "(declare-sort Temporary 0)").unwrap();
    assert_eq!(driver.check(control), Ok(Decision::Sat));
}

#[test]
fn declared_sort_names_can_be_shadowed_by_alias_parameters() {
    let script =
        read("(declare-sort U 0)(define-sort Identity (U) U)(declare-const x (Identity Int))")
            .unwrap();
    assert_eq!(script.constants[0].1, term::Sort::Int);
    for source in [
        "(declare-sort U 0)(declare-const x (U Int))",
        "(declare-sort U 0)(declare-const x U)",
    ] {
        assert!(read(source).is_err(), "{source}");
    }
}

#[test]
fn sort_aliases_keep_named_refusals_and_sorted_macro_parameters() {
    let script = read(
        "(define-sort Number () Int)(define-sort Flag () Bool)\
        (define-fun number ((x Number)) Number x)(define-fun flag ((x Flag)) Flag x)\
        (assert (= (number 1) 1))(assert (flag true))",
    )
    .unwrap();
    for root in script.roots {
        assert_eq!(script.arena.sort(root), &term::Sort::Bool);
    }
    for source in [
        "(define-sort Number () Int)(declare-const x Number)(define-fun x () Number 0)",
        "(define-sort Number () Int)(declare-const x Number)(assert (! true :named x))",
        "(define-sort Number () Int)(define-fun x () Number 0)(declare-const x Number)",
        "(define-sort Flag () Bool)(assert (! true :named x))(define-fun x () Flag true)",
        "(define-sort Flag () Bool)(assert (! true :named x))(assert (! true :named x))",
    ] {
        assert!(read(source).is_err(), "{source}");
    }
}
