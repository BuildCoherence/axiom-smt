use super::*;
use crate::query::CheckLimits;

fn commands(text: &str) -> Vec<SExpr> {
    parse(text).unwrap()
}
fn control() -> Rc<CheckControl> {
    Rc::new(CheckControl::new(&CheckLimits::default()))
}
fn checked(text: &str, mode: Mode) -> bool {
    let forms = commands(text);
    unsat(&forms.iter().collect::<Vec<_>>(), mode, &control()).is_some()
}

#[test]
fn three_datatype_schemas_publish_only_checked_refutations_in_each_lane() {
    for mode in [Mode::Integer, Mode::Real, Mode::Nonlinear, Mode::BitVector] {
        let (sort, a, b) = if matches!(mode, Mode::BitVector) {
            ("(_ BitVec 4)", "#x1", "#x2")
        } else {
            ("Int", "1", "2")
        };
        for assertion in [
            format!("(= (box {a}) other)"),
            format!("(= (box {a}) (box {b}))"),
            format!("(not (= (field (box {a})) {a}))"),
            format!("(and (= x (box {a})) (not (= (field x) {a})))"),
        ] {
            assert!(checked(&format!("(declare-datatype D ((box (field {sort})) (other))) (declare-const x D) (assert {assertion})"), mode), "{assertion}");
        }
    }
}

#[test]
fn boolean_injectivity_uses_equivalence_for_both_truth_values() {
    assert!(checked(
        "(declare-datatype D ((box (flag Bool)))) (assert (= (box true) (box false)))",
        Mode::Integer
    ));
    assert!(!checked(
        "(declare-datatype D ((box (flag Bool)))) (assert (distinct (box true) (box false)))",
        Mode::Integer
    ));
}

#[test]
fn wrong_constructor_selectors_and_missing_match_premises_stay_satisfiable() {
    let prefix = "(declare-datatype L ((nil) (cons (hd Int) (tl L)))) (declare-const x L)";
    for suffix in [
        "(assert (= (hd nil) 5)) (assert (= (tl nil) (cons 1 nil))) (assert ((_ is cons) (tl nil)))",
        "(assert (or (= x (cons 1 nil)) (= x nil))) (assert (= (hd x) 2))",
        "(assert (= (tl x) x))",
        "(assert (not (= x (cons (hd x) (tl x)))))",
    ] { assert!(!checked(&format!("{prefix} {suffix}"), Mode::Integer), "{suffix}"); }
}

#[test]
fn codes_are_independent_of_fields_and_real_fields_are_never_rounded() {
    assert!(!checked("(declare-datatype P ((p (f Int)) (q (g Int)))) (declare-const x P) (declare-const y P) (assert (= x (p 1))) (assert (= y (q 1))) (assert (distinct x y))", Mode::Integer));
    assert!(!checked("(declare-datatype R ((mk (re Real) (in Int)))) (declare-const x R) (assert (> (re x) 0.0)) (assert (< (re x) 1.0))", Mode::Real));
    assert!(!checked("(declare-datatype Q ((pr (a Int) (b Int)))) (declare-const p Q) (assert (= (* (a p) (a p)) 4294967296)) (assert (< (a p) 0))", Mode::Nonlinear));
}

#[test]
fn parametric_instances_and_duplicate_names_are_refused_before_lowering() {
    assert!(!checked("(declare-datatypes ((PL 1)) ((par (T) ((pnil) (pcons (phd T) (ptl (PL T))))))) (assert (= (ptl (as pnil (PL Int))) (pcons 1 (as pnil (PL Int))))) (assert (= (ptl (as pnil (PL Bool))) (as pnil (PL Bool))))", Mode::Integer));
    for declarations in [
        "(declare-datatype D ((a (f Int)) (b (f Int))))",
        "(declare-datatype D ((a) (a)))",
    ] {
        assert!(!checked(
            &format!("{declarations} (assert false)"),
            Mode::Integer
        ));
    }
}

fn expanded() -> Vec<SExpr> {
    let mut text = "(declare-datatype B ((mk (v (_ BitVec 16))))) (declare-const x0 (_ BitVec 16)) (define-fun g0 ((y (_ BitVec 16))) Bool (= (v (mk y)) y))".to_owned();
    for index in 0..9 {
        text.push_str(&format!("(define-fun g{} ((y (_ BitVec 16))) Bool (and (g{index} y) (g{index} (bvadd y (_ bv{} 16)))))", index + 1, 1usize << index));
    }
    text.push_str(
        "(declare-datatype C ((r) (g) (b))) (declare-const c C) (assert (= c b)) (assert (g9 x0))",
    );
    commands(&text)
}

#[test]
fn expanded_bv_capacity_counts_the_ground_dag_and_refuses_one_more_than_it_holds() {
    let forms = expanded();
    let original = Original::read(&forms.iter().collect::<Vec<_>>(), &control()).unwrap();
    let binding = Binding::new(&original.input, &control()).unwrap();
    let codes = binding.codes(&control()).unwrap();
    let mut round = Round::new(
        &original,
        Vec::new(),
        codes.width(),
        Mode::BitVector,
        &control(),
    )
    .unwrap();
    round.admit(&original, &control()).unwrap();
    let terms = Round::nodes(&original, &[], &control()).unwrap();
    let count = terms
        .iter()
        .filter(|&&term| matches!(original.ty(term), Ok(Ty::Named(ref n)) if n == "B"))
        .count();
    assert_eq!(count, 512);
    assert!(round.width >= 9);
    round = Round::new(&original, Vec::new(), 8, Mode::BitVector, &control()).unwrap();
    assert!(round
        .admit(&original, &control())
        .unwrap_err()
        .contains("capacity"));
    let forms = commands("(declare-datatype D ((a) (b) (c))) (assert (distinct a b c))");
    let original = Original::read(&forms.iter().collect::<Vec<_>>(), &control()).unwrap();
    let round = Round::new(&original, Vec::new(), 1, Mode::BitVector, &control()).unwrap();
    assert!(round
        .admit(&original, &control())
        .unwrap_err()
        .contains("capacity"));
    let expanded = expanded();
    assert!(unsat(
        &expanded.iter().collect::<Vec<_>>(),
        Mode::BitVector,
        &control()
    )
    .is_none());
}

#[test]
fn original_typing_refuses_code_arithmetic_and_cross_sort_equalities() {
    for suffix in [
        "(assert (= a 0))",
        "(assert (> a 0))",
        "(assert (= (+ a 1) 2))",
        "(assert (= (bvadd a #x0) #x1))",
    ] {
        let forms = commands(&format!("(declare-datatype D ((a))) {suffix}"));
        assert!(Original::read(&forms.iter().collect::<Vec<_>>(), &control()).is_err());
    }
    for suffix in [
        "(assert (= (to_int 0.5) 0))",
        "(assert (is_int 0.5))",
        "(assert ((_ divisible 2) 4))",
    ] {
        let forms = commands(&format!("(declare-datatype D ((a))) {suffix}"));
        assert!(Original::read(&forms.iter().collect::<Vec<_>>(), &control()).is_err());
    }
}

#[test]
fn admission_refuses_missing_roots_extra_coverage_bounds_and_changed_literals() {
    let forms = commands("(declare-datatype D ((a) (b))) (assert (= a b))");
    for change in 0..5 {
        let mut original = Original::read(&forms.iter().collect::<Vec<_>>(), &control()).unwrap();
        let witnesses = original.witnesses(&control()).unwrap();
        let mut round = Round::new(&original, witnesses, 2, Mode::Integer, &control()).unwrap();
        match change {
            0 => {
                round.forms.pop();
            }
            1 => {
                round.forms.extend(commands("(assert true)"));
            }
            2 => {
                round.forms[0] = commands("(define-fun |dt!n0| () Int 0)").remove(0);
            }
            3 => {
                round.witnesses[0].clause[0].positive = true;
            }
            _ => {
                round.forms[0] = commands("(declare-fun |foreign| () Int)").remove(0);
            }
        }
        assert!(
            round.admit(&original, &control()).is_err(),
            "change {change}"
        );
    }
}

#[test]
fn admission_reads_actual_code_widths_and_printed_clause_signs() {
    let forms = commands("(declare-datatype D ((a) (b))) (assert (= a b))");
    for wrong_width in [true, false] {
        let mut original = Original::read(&forms.iter().collect::<Vec<_>>(), &control()).unwrap();
        let witnesses = original.witnesses(&control()).unwrap();
        let mut round = Round::new(&original, witnesses, 2, Mode::BitVector, &control()).unwrap();
        if wrong_width {
            let symbol = node_name(round.terms[0]);
            round.forms[0] =
                commands(&format!("(declare-fun |{symbol}| () (_ BitVec 1))")).remove(0);
        } else {
            let equality = node_name(round.witnesses[0].clause[0].equality);
            *round.forms.last_mut().unwrap() =
                commands(&format!("(assert |{equality}|)")).remove(0);
        }
        assert!(round.admit(&original, &control()).is_err());
    }
}

#[test]
fn matching_selector_admission_requires_the_original_constructor_premise() {
    let forms = commands("(declare-datatype D ((box (field Int)))) (declare-const x D) (assert (= x (box 1))) (assert (= (field x) 2))");
    let mut original = Original::read(&forms.iter().collect::<Vec<_>>(), &control()).unwrap();
    let mut witnesses = original.witnesses(&control()).unwrap();
    let witness = witnesses
        .iter_mut()
        .find(|w| matches!(w.lemma, Lemma::Match { .. }))
        .unwrap();
    let binding = Binding::new(&original.input, &control()).unwrap();
    binding.check(witness, &control()).unwrap();
    witness.clause.remove(0);
    assert!(binding.check(witness, &control()).is_err());
}

#[test]
fn injectivity_refuses_distinct_constructors_even_when_their_field_sorts_match() {
    let forms = commands("(declare-datatype D ((c (f Int)) (d (g Int)))) (assert (= (c 1) (d 2)))");
    let mut original = Original::read(&forms.iter().collect::<Vec<_>>(), &control()).unwrap();
    let equality = original.input.assertions[0];
    let sides: Vec<_> = original
        .input
        .context
        .term(equality)
        .unwrap()
        .arguments()
        .collect();
    let left = original
        .input
        .context
        .term(sides[0])
        .unwrap()
        .arguments()
        .next()
        .unwrap();
    let right = original
        .input
        .context
        .term(sides[1])
        .unwrap()
        .arguments()
        .next()
        .unwrap();
    let conclusion = original.input.context.equal(left, right).unwrap();
    let witness = Witness {
        lemma: Lemma::Injective {
            first: sides[0],
            second: sides[1],
            field: 0,
        },
        clause: vec![
            Literal {
                equality,
                positive: false,
            },
            Literal {
                equality: conclusion,
                positive: true,
            },
        ],
    };
    assert!(Binding::new(&original.input, &control())
        .unwrap()
        .check(&witness, &control())
        .is_err());
}

fn feed(driver: &mut crate::script_route::ufla::Driver, text: &str) {
    use crate::reader::Syntax;
    use crate::script_route::ScriptDriver;
    for form in commands(text) {
        let syntax = Syntax::from_tree(&form);
        driver.command(syntax.root(), &control()).unwrap();
    }
}

#[test]
fn scopes_rebuild_datatype_declarations_and_cores_replay_only_live_original_names() {
    use crate::script_route::{Decision, ScriptDriver};
    let mut driver = crate::script_route::ufla::Driver::new("QF_UFDTLIA").unwrap();
    driver.push(Some(1)).unwrap().unwrap();
    feed(&mut driver, "(declare-datatype D ((A) (B))) (declare-const x D) (declare-const y D) (assert (! (= x A) :named first)) (assert (! (= y B) :named second)) (assert (! (= x y) :named third))");
    assert_eq!(driver.check(control()).unwrap(), Decision::Unsat);
    assert_eq!(
        driver.core(&CheckLimits::default()).unwrap().unwrap(),
        vec!["first", "second", "third"]
    );
    let token = crate::query::CancellationToken::new();
    token.cancel();
    assert!(driver
        .core(&CheckLimits {
            cancellation: Some(token),
            ..CheckLimits::default()
        })
        .unwrap()
        .is_err());
    driver.pop(Some(1)).unwrap().unwrap();
    assert!(driver.core(&CheckLimits::default()).unwrap().is_err());
    feed(
        &mut driver,
        "(declare-datatype D ((A) (B (f Int)))) (declare-const z D) (assert (= z (B 1)))",
    );
    assert_eq!(driver.check(control()).unwrap(), Decision::Sat);
    assert!(driver.core(&CheckLimits::default()).unwrap().is_err());
}

#[test]
fn duplicate_core_names_are_refused_and_plain_arithmetic_does_not_gain_cores() {
    use crate::script_route::{Decision, ScriptDriver};
    let mut driver = crate::script_route::ufla::Driver::new("QF_UFDTLIA").unwrap();
    feed(&mut driver, "(declare-datatype D ((A) (B))) (assert (! (= A B) :named repeated)) (assert (! true :named repeated))");
    assert_eq!(driver.check(control()).unwrap(), Decision::Unsat);
    assert!(driver.core(&CheckLimits::default()).unwrap().is_err());
    let mut driver = crate::script_route::ufla::Driver::new("QF_UFLIA").unwrap();
    assert!(driver.core(&CheckLimits::default()).is_none());
}

#[test]
fn numeral_symbol_integer_declaration() {
    use crate::script_route::{Decision, ScriptDriver};
    let mut driver = crate::script_route::ufla::Driver::new("QF_UFDTLIA").unwrap();
    feed(
        &mut driver,
        r#"(declare-datatype D ((A) (B)))
(declare-fun |1| () Int)
(declare-fun d () D)
(assert (= d A))
(assert (distinct 1 (as |1| Int)))"#,
    );
    // Satisfiable (the quoted name is a symbol, not the numeral); TOKEN-KIND-2 reads it kind-first and may answer
    // sat. A numeral read as the symbol would refute it, so only unsat shows that defect.
    let decision = driver.check(control()).unwrap();
    assert!(
        matches!(decision, Decision::Sat | Decision::Unknown),
        "{decision:?} {:?}",
        driver.reason()
    );
}

#[test]
fn numeral_symbol_binary_declaration() {
    use crate::script_route::{Decision, ScriptDriver};
    let mut driver = crate::script_route::ufla::Driver::new("QF_UFBVDT").unwrap();
    feed(
        &mut driver,
        r#"(declare-datatypes ((W 0)) (((wnil) (wcons (whd (_ BitVec 4)) (wtl W)))))
(declare-fun |#b0001| () (_ BitVec 4))
(declare-fun w () W)
(assert (= w wnil))
(assert (distinct #b0001 (as |#b0001| (_ BitVec 4))))"#,
    );
    assert_eq!(
        driver.check(control()).unwrap(),
        Decision::Unknown,
        "{:?}",
        driver.reason()
    );
}

#[test]
fn numeral_symbol_decimal_declaration() {
    use crate::script_route::{Decision, ScriptDriver};
    let mut driver = crate::script_route::ufla::Driver::new("QF_UFDTLIRA").unwrap();
    feed(
        &mut driver,
        r#"(declare-datatype D ((A) (B)))
(declare-fun |1.0| () Real)
(declare-fun d () D)
(assert (= d A))
(assert (distinct 1.0 (as |1.0| Real)))"#,
    );
    // Satisfiable (the quoted name is a symbol, not the numeral); TOKEN-KIND-2 reads it kind-first and may answer
    // sat. A numeral read as the symbol would refute it, so only unsat shows that defect.
    let decision = driver.check(control()).unwrap();
    assert!(
        matches!(decision, Decision::Sat | Decision::Unknown),
        "{decision:?} {:?}",
        driver.reason()
    );
}

#[test]
fn numeral_symbol_satisfiable_core_request() {
    use crate::script_route::{Decision, ScriptDriver};
    let mut driver = crate::script_route::ufla::Driver::new("QF_UFDTLIA").unwrap();
    feed(
        &mut driver,
        r#"(declare-datatype D ((A) (B)))
(declare-fun |1| () Int)
(declare-fun d () D)
(assert (! (= d A) :named a1))
(assert (! (distinct 1 (as |1| Int)) :named a2))"#,
    );
    // Satisfiable (the quoted name is a symbol, not the numeral); TOKEN-KIND-2 reads it kind-first and may answer
    // sat. A numeral read as the symbol would refute it, so only unsat shows that defect.
    let decision = driver.check(control()).unwrap();
    assert!(
        matches!(decision, Decision::Sat | Decision::Unknown),
        "{decision:?} {:?}",
        driver.reason()
    );
    assert!(driver.core(&CheckLimits::default()).unwrap().is_err());
}

#[test]
fn numeral_symbol_datatype_field() {
    use crate::script_route::{Decision, ScriptDriver};
    let mut driver = crate::script_route::ufla::Driver::new("QF_UFDTLIA").unwrap();
    feed(
        &mut driver,
        r#"(declare-datatypes ((L 0)) (((nil) (cons (hd Int) (tl L)))))
(declare-fun |1| () Int)
(declare-fun l () L)
(assert (= (as l L) (cons 1 nil)))
(assert (distinct (hd l) |1|))"#,
    );
    assert_eq!(
        driver.check(control()).unwrap(),
        Decision::Unknown,
        "{:?}",
        driver.reason()
    );
}

#[test]
fn numeral_symbol_let_binding() {
    use crate::script_route::{Decision, ScriptDriver};
    let mut driver = crate::script_route::ufla::Driver::new("QF_UFDTLIA").unwrap();
    feed(
        &mut driver,
        r#"(declare-datatype D ((A) (B)))
(declare-fun x () Int)
(declare-fun d () D)
(assert (= d A))
(assert (let ((|1| x)) (distinct 1 (as |1| Int))))"#,
    );
    // Satisfiable (the quoted name is a symbol, not the numeral); TOKEN-KIND-2 reads it kind-first and may answer
    // sat. A numeral read as the symbol would refute it, so only unsat shows that defect.
    let decision = driver.check(control()).unwrap();
    assert!(
        matches!(decision, Decision::Sat | Decision::Unknown),
        "{decision:?} {:?}",
        driver.reason()
    );
}

#[test]
fn numeral_symbol_macro_parameter() {
    use crate::script_route::{Decision, ScriptDriver};
    let mut driver = crate::script_route::ufla::Driver::new("QF_UFDTLIA").unwrap();
    feed(
        &mut driver,
        r#"(declare-datatype D ((A) (B)))
(declare-fun x () Int)
(declare-fun d () D)
(assert (= d A))
(define-fun f ((|1| Int)) Bool (distinct 1 |1|))
(assert (f x))
(assert (= x (as x Int)))"#,
    );
    // Satisfiable (the quoted name is a symbol, not the numeral); TOKEN-KIND-2 reads it kind-first and may answer
    // sat. A numeral read as the symbol would refute it, so only unsat shows that defect.
    let decision = driver.check(control()).unwrap();
    assert!(
        matches!(decision, Decision::Sat | Decision::Unknown),
        "{decision:?} {:?}",
        driver.reason()
    );
}
