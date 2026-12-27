use super::*;
use crate::certify::real_eval::{
    evaluate_originals, RealEvalValue, RealEvaluation, RealLimits, RealModel, RealRoots,
};
use crate::elaboration::real_syntax::file_driver::{read_events, PreparedEvent};
use crate::elaboration::real_syntax::int_lowering::{Failure, Limits, Meter};
use crate::query::CheckLimits;

fn control() -> CheckControl {
    CheckControl::new(&CheckLimits::default())
}

#[test]
fn positive_sum_needs_disjoint_pairs_and_a_strict_remainder() {
    let proves = |sign: &str, terms: &str| {
        let script = format!(
            "(set-logic QF_NRA)(declare-const x Real)(declare-const y Real)(declare-const z Real)
            (assert (and (> x 0) (< 0 y) {sign} (= 0 (+ (* x x) (* y y) {terms}))))"
        );
        let logic = RealSyntaxLogic::QfNra;
        let prepared = originals(&script, logic);
        let source = Source::read(&script, logic, &prepared.symbols, &control()).unwrap();
        source.positive_contradiction(&control())
    };
    let pos = "(> z 0)";
    let square = "(- (* 2 x y)) z";
    assert!(proves(pos, square));
    for sign in ["(>= z 0)", "(or (> z 0) (= z 0))", "(< z 0)", "(> 0 z)"] {
        assert!(!proves(sign, square));
    }
    for terms in [
        "(- (* 2 x y)) 0",
        "(- (* 3 x y)) z",
        "(- (* 2 x z)) y",
        "(- (* 2 x y)) (- (* 2 x y)) z",
        "(- (* 2 x y)) (/ z 0)",
    ] {
        assert!(!proves(pos, terms));
    }
}

#[test]
fn polynomial_reduction_divides_only_by_strictly_positive_factors() {
    let proves = |guard: &str, relation: &str| {
        let script = format!(
            "(set-logic QF_NRA)(declare-const x Real)(declare-const y Real)(declare-const z Real)
            (declare-const c Real)(declare-const v Real)(declare-const w Real)(declare-const u Real)
            (assert (and (< (- x) 0) (> 0 (- y)) (> z 0) {guard}
                (= 0 (+ (* c v) (- (* c y))))
                (= 0 (+ (* 2 x v) (- (* 2 x y)) (* z w) (- (* z y))))
                ({relation} (+ u x (- w)) 0)
                (= 0 (+ (* x x) (* y y) (- (* 2 x u)) z))))"
        );
        let logic = RealSyntaxLogic::QfNra;
        let prepared = originals(&script, logic);
        let source = Source::read(&script, logic, &prepared.symbols, &control()).unwrap();
        source.positive_contradiction(&control())
    };
    assert!(proves("(> c 0)", "="));
    // x=y=1, z=u=2, w=3, c=0, v=-1 satisfies the relaxed guard.
    assert!(!proves("(>= c 0)", "="));
    assert!(!proves("(<= c 0)", "="));
    assert!(!proves("(> c 0)", ">="));
}

#[test]
fn nonlinear_source_root_count_uses_the_private_read() {
    for logic in [RealSyntaxLogic::QfNia, RealSyntaxLogic::QfNra] {
        let name = if logic.is_integer() {
            "QF_NIA"
        } else {
            "QF_NRA"
        };
        let raw = format!("(set-logic {name})(assert true)");
        let forged = format!("{raw}(assert false)");
        let prepared = originals(&forged, logic);
        let mut source = Source::read(&raw, logic, &prepared.symbols, &control()).unwrap();
        source.originals = originals(&forged, logic);
        assert!(matches!(
            source.matches(&prepared, &control()),
            Err(Unbound::Count {
                read: 1,
                lowered: 2
            })
        ));
    }
}

fn originals(text: &str, logic: RealSyntaxLogic) -> Originals {
    let control = control();
    let limits = Limits::corpus();
    let mut meter = Meter {
        control: &control,
        used: 0,
        bound: limits.work,
        bits: limits.bits,
    };
    let mut originals = Originals::new();
    let events = read_events(
        &mut text.as_bytes(),
        "script",
        logic,
        &control,
        limits.work,
        |event, env, defs| {
            if let PreparedEvent::Assertion { ordinal, graph } = event {
                originals.append(&graph, &defs.graph, env, ordinal, &mut meter)?;
            }
            Ok::<(), Failure>(())
        },
    );
    assert!(events.result.is_ok(), "{text}");
    originals
}

fn script(logic: RealSyntaxLogic, body: &str) -> String {
    let (name, sort) = if logic.is_integer() {
        ("QF_NIA", "Int")
    } else {
        ("QF_NRA", "Real")
    };
    format!("(set-logic {name})(declare-const x {sort})(declare-const y {sort})(declare-const z {sort})\
        (assert (= x 2))(assert (= y 3))(assert (= z 5))(assert {body})(check-sat)")
}

fn model(originals: &Originals) -> RealModel {
    let values = originals
        .symbols
        .iter()
        .map(|symbol| {
            let value = match symbol.name.as_str() {
                "x" => 2,
                "y" => 3,
                "z" => 5,
                _ => panic!("unexpected symbol"),
            };
            if symbol.result_sort == RealSort::Int {
                RealEvalValue::Int(value.into())
            } else {
                RealEvalValue::Real(RealRational::from_parts(value.into(), 1.into()))
            }
        })
        .collect::<Vec<_>>();
    RealModel {
        symbols: originals.symbols.clone().into(),
        symbol_values: (0..values.len()).map(|i| Some(i as u32)).collect(),
        values: values.into(),
        interpretations: vec![None; originals.symbols.len()].into(),
        exceptional: Box::new([]),
    }
}

fn truth(originals: &Originals, model: &RealModel) -> bool {
    let roots = RealRoots {
        assertions: originals.roots.clone().into(),
        assumptions: Box::new([]),
    };
    matches!(evaluate_originals(&originals.nodes, &roots, model, &RealLimits::unbounded(), &control()), RealEvaluation::Decided(verdict) if verdict.first_false.is_none() && verdict.assertions.iter().all(|value| *value))
}

#[test]
fn nonlinear_source_rejects_each_preparation_slip_for_sat() {
    for logic in [RealSyntaxLogic::QfNia, RealSyntaxLogic::QfNra] {
        let division = if logic.is_integer() {
            ("(= (div y x) 0)", "(= (div y z) 0)")
        } else {
            ("(= (/ x y) 1)", "(= (/ x x) 1)")
        };
        for (read, changed) in [
            ("(not (<= x x))", "(not (< x x))"),
            ("(= (- x) 2)", "(= x 2)"),
            ("(= (* x y) 10)", "(= (* x z) 10)"),
            ("(and (> x 0) (< y 0))", "(> x 0)"),
            ("(= x 3)", "(= x 2)"),
            division,
        ] {
            let prepared = originals(&script(logic, changed), logic);
            let mut source =
                Source::read(&script(logic, read), logic, &prepared.symbols, &control()).unwrap();
            assert!(truth(&prepared, &model(&prepared)), "{changed}");
            assert!(!truth(&source.originals, &model(&prepared)), "{read}");
            assert!(
                source.matches(&prepared, &control()).is_err(),
                "{read} -> {changed}"
            );
        }
    }
}

#[test]
fn nonlinear_source_rejects_each_preparation_slip_for_unsat() {
    for logic in [RealSyntaxLogic::QfNia, RealSyntaxLogic::QfNra] {
        let division = if logic.is_integer() {
            ("(= (div y x) 1)", "(= (div y z) 1)")
        } else {
            ("(= (* (/ x y) 3) 2)", "(= (* (/ x z) 3) 2)")
        };
        for (read, changed) in [
            ("(<= x x)", "(< x x)"),
            ("(= (- x) (- 2))", "(= x (- 2))"),
            ("(= (* x y) 6)", "(= (* x z) 6)"),
            ("(and (> x 0) (< y 0))", "(< y 0)"),
            ("(= x 2)", "(= x 3)"),
            division,
        ] {
            let prepared = originals(&script(logic, changed), logic);
            let mut source =
                Source::read(&script(logic, read), logic, &prepared.symbols, &control()).unwrap();
            assert!(!truth(&prepared, &model(&prepared)), "{changed}");
            assert!(
                source.matches(&prepared, &control()).is_err(),
                "{read} -> {changed}"
            );
        }
    }
}

#[test]
fn nonlinear_source_binds_all_operators_scopes_and_definitions() {
    for logic in [RealSyntaxLogic::QfNia, RealSyntaxLogic::QfNra] {
        let division = if logic.is_integer() {
            "(= (div y x 1) 1)(= (mod y x) 1)(= (abs (- x)) 2)((_ divisible 2) x)"
        } else {
            "(= (/ y x 1) 1.5) true"
        };
        for body in [
            "(= (+ x y z) 10)",
            "(= (+ x (+ y z)) 10)",
            "(= (- z y x) 0)",
            "(= (* x y z) 30)",
            "(= (* (- x) y z) (- 30))",
            "(< x y z)",
            "(<= x y z)",
            "(> z y x)",
            "(>= z y x)",
            "(distinct x y z)",
            "(= x 2)",
            "(not false)",
            "(or false true)",
            "(and true true)",
            "(xor true false)",
            "(=> false true false)",
            "(= (ite true x y) 2)",
            "(ite false false true)",
            "(let ((a x) (x y)) (= (+ a x) 5))",
            "(! (= x 2) :named a)",
        ] {
            let script = script(logic, body);
            let prepared = originals(&script, logic);
            let mut source = Source::read(&script, logic, &prepared.symbols, &control()).unwrap();
            assert!(truth(&source.originals, &model(&prepared)), "{body}");
            source.matches(&prepared, &control()).unwrap();
        }
        let text =
            script(logic, "true").replace("(assert true)", &format!("(assert (and {division}))"));
        let prepared = originals(&text, logic);
        let mut source = Source::read(&text, logic, &prepared.symbols, &control()).unwrap();
        source.matches(&prepared, &control()).unwrap();
        assert!(truth(&source.originals, &model(&prepared)));
        let sort = if logic.is_integer() { "Int" } else { "Real" };
        let text = script(logic, "(= (f x) 5)").replace(
            "(assert (= x 2))",
            &format!("(define-fun f ((a {sort})) {sort} (let ((x a)) (+ x y)))(assert (= x 2))"),
        );
        let prepared = originals(&text, logic);
        let mut source = Source::read(&text, logic, &prepared.symbols, &control()).unwrap();
        source.matches(&prepared, &control()).unwrap();
        assert!(truth(&source.originals, &model(&prepared)));
    }
}

#[test]
fn nonlinear_source_omits_unused_bindings_and_function_arguments() {
    for logic in [RealSyntaxLogic::QfNia, RealSyntaxLogic::QfNra] {
        let (name, sort) = if logic.is_integer() {
            ("QF_NIA", "Int")
        } else {
            ("QF_NRA", "Real")
        };
        for body in ["(let ((unused y)) (= x 2))", "(f y)"] {
            let text = format!("(set-logic {name})(declare-const x {sort})(declare-const y {sort})(define-fun f ((a {sort})) Bool true)(assert {body})(check-sat)");
            let prepared = originals(&text, logic);
            let mut source = Source::read(&text, logic, &prepared.symbols, &control()).unwrap();
            source.matches(&prepared, &control()).unwrap();
            assert!(truth(&source.originals, &model(&prepared)));
            assert!(!source.originals.nodes.iter().any(
                |node| matches!(node.kind, K::Variable(id) if id as usize >= prepared.symbols.len())
            ));
        }
    }
}

#[test]
fn nonlinear_source_refuses_invalid_roots_nodes_symbols_and_stops() {
    let logic = RealSyntaxLogic::QfNia;
    let text = script(logic, "(= (* x y) 6)");
    for damage in 0..4 {
        let mut prepared = originals(&text, logic);
        let mut source = Source::read(&text, logic, &prepared.symbols, &control()).unwrap();
        match damage {
            0 => {
                prepared.roots.pop();
            }
            1 => prepared.roots[0].position += 1,
            2 => prepared.nodes.last_mut().unwrap().args = vec![u32::MAX].into(),
            _ => {
                prepared
                    .nodes
                    .iter_mut()
                    .find(|node| node.constant.is_some())
                    .unwrap()
                    .constant = Some(RealRational::from_parts(1.into(), 0.into()))
            }
        }
        assert!(source.matches(&prepared, &control()).is_err());
    }
    let mut prepared = originals(&text, logic);
    prepared.symbols[0].result_sort = RealSort::Real;
    assert!(Source::read(&text, logic, &prepared.symbols, &control()).is_err());
    let prepared = originals(&text, logic);
    for body in ["x", "(ite true x false)", "(not x)", "(unsupported x)"] {
        assert!(Source::read(&script(logic, body), logic, &prepared.symbols, &control()).is_err());
    }
    assert!(Source::read(
        "(set-logic QF_NIA)(declare-sort U 0)(declare-const a U)(assert (= a a))",
        logic,
        &[],
        &control()
    )
    .is_err());
    assert!(Source::read(&text, logic, &[], &control()).is_err());
    let token = crate::query::CancellationToken::new();
    token.cancel();
    let stopped = CheckControl::new(&CheckLimits {
        cancellation: Some(token),
        ..CheckLimits::default()
    });
    let mut source = Source::read(&text, logic, &prepared.symbols, &control()).unwrap();
    assert!(source.matches(&prepared, &stopped).is_err());
    assert!(Source::read(&text, logic, &prepared.symbols, &stopped).is_err());
    let parsed = pipe::read_nonlinear(&mut text.as_bytes(), &control(), logic).unwrap();
    let mut nodes = Nodes {
        parsed: &parsed,
        symbols: &prepared.symbols,
        symbol_ids: Default::default(),
        store: Interner::default(),
        work: super::super::WORK_BUDGET,
        integer: true,
    };
    assert!(nodes.charge(1).is_err());
    nodes.work = 0;
    let large = crate::exact::ExactInteger::from(2).pow(Limits::corpus().bits as u32);
    assert!(nodes.constant(ExactRational::from_integer(large)).is_err());
}

#[test]
fn nonlinear_source_matches_integer_product_expansion_and_rejects_changed_operand() {
    for logic in [RealSyntaxLogic::QfNia, RealSyntaxLogic::QfNra] {
        let prepared = originals(&script(logic, "(= (* x y z) 30)"), logic);
        for read in ["(= (* x y z) 30)", "(= (* (* x y) z) 30)"] {
            let mut source =
                Source::read(&script(logic, read), logic, &prepared.symbols, &control()).unwrap();
            if logic == RealSyntaxLogic::QfNra && read.contains("(* (*") {
                assert!(source.matches(&prepared, &control()).is_err());
            } else {
                source.matches(&prepared, &control()).unwrap();
                assert!(truth(&source.originals, &model(&prepared)), "{read}");
            }
        }
        let mut forged = Source::read(
            &script(logic, "(= (* x y x) 30)"),
            logic,
            &prepared.symbols,
            &control(),
        )
        .unwrap();
        assert!(forged.matches(&prepared, &control()).is_err());
    }
}
