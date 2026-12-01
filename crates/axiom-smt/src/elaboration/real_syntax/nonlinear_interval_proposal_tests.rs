use super::super::interval::Domain;
use super::*;
use crate::elaboration::real_syntax::{lowering::NonlinearSource, nonlinear_bounded};
use crate::query::CheckLimits;

fn control() -> CheckControl {
    CheckControl::new(&CheckLimits::default())
}

fn orthant(integer: bool, negative: bool, closed: bool) -> (String, RealSyntaxLogic) {
    let (name, sort, logic) = if integer {
        ("QF_NIA", "Int", RealSyntaxLogic::QfNia)
    } else {
        ("QF_NRA", "Real", RealSyntaxLogic::QfNra)
    };
    let mut script = format!("(set-logic {name})");
    for id in 0..6 {
        write!(script, "(declare-const x{id} {sort})").unwrap();
    }
    script.push_str("(assert (or false (and");
    for id in 0..6 {
        let relation = if closed && id == 0 { ">=" } else { ">" };
        write!(script, "({relation} x{id} 0)").unwrap();
    }
    script.push_str("(= (+");
    for coefficient in 1..=192 {
        let coefficient = if negative {
            format!("(- {coefficient})")
        } else {
            coefficient.to_string()
        };
        write!(script, "(* {coefficient} x0 x1 x2 x3 x4 x5)").unwrap();
    }
    script.push_str(") 0))))(check-sat)");
    (script, logic)
}

fn capture(script: &str, logic: RealSyntaxLogic) -> Originals {
    nonlinear_bounded::read_originals(script, logic, &control()).unwrap()
}

#[test]
fn nonlinear_interval_proposal_propagates_strict_orthants_before_large_arithmetic_sweeps() {
    for integer in [false, true] {
        for negative in [false, true] {
            let (script, logic) = orthant(integer, negative, false);
            let original = capture(&script, logic);
            let active = control().within_work(WORK);
            let proof = propose(&original, &active).expect("strict orthant sign contradiction");
            let first_product = proof
                .iter()
                .position(|step| {
                    step.rule == Rule::Forward && original.nodes[step.node as usize].kind == K::Mul
                })
                .unwrap();
            let mut bounded = std::collections::BTreeSet::new();
            for step in &proof[..first_product] {
                if let Rule::Backward(slot) = step.rule {
                    let node = &original.nodes[step.node as usize];
                    if let K::Variable(symbol) = original.nodes[node.args[slot] as usize].kind {
                        bounded.insert(symbol);
                    }
                }
            }
            assert_eq!(bounded.len(), 6);
            let mut source =
                NonlinearSource::read(&script, logic, &original.symbols, &control()).unwrap();
            assert!(source.check_interval_proof(&original, &proof, &active));
            assert!(refutes(&mut source, &original, &control()));
            let mut corrupted = proof.clone();
            let step = corrupted.iter_mut().find(|step| matches!(step.rule, Rule::Backward(slot) if matches!(original.nodes[original.nodes[step.node as usize].args[slot] as usize].kind, K::Variable(_)))).unwrap();
            step.value = Domain::Empty;
            assert!(!source.check_interval_proof(&original, &corrupted, &control()));
            assert_eq!(
                super::super::check(&script, logic, Rc::new(control())).0,
                ScriptAnswer::Unsat
            );
        }
    }
}

#[test]
fn nonlinear_interval_proposal_keeps_zero_boundary_witnesses_and_honors_stops() {
    for integer in [false, true] {
        let (script, logic) = orthant(integer, false, true);
        let original = capture(&script, logic);
        let mut source =
            NonlinearSource::read(&script, logic, &original.symbols, &control()).unwrap();
        assert!(!refutes(&mut source, &original, &control()));
        let values = original
            .symbols
            .iter()
            .map(|symbol| {
                let value = i32::from(symbol.name != "x0");
                if integer {
                    RealEvalValue::Int(value.into())
                } else {
                    RealEvalValue::Real(RealRational::from_parts(value.into(), 1.into()))
                }
            })
            .collect();
        let point = super::super::model_of(&source.originals, values);
        let roots = RealRoots {
            assertions: source.originals.roots.clone().into(),
            assumptions: Box::new([]),
        };
        assert!(super::super::satisfies(
            &source.originals,
            &roots,
            &point,
            &Limits::corpus(),
            &control()
        ));
    }
    let (script, logic) = orthant(false, false, false);
    let original = capture(&script, logic);
    let parent = control();
    assert!(propose(&original, &parent.within_work(1)).is_none());
    assert!(parent.poll().is_ok());
    let proof = propose(&original, &parent).unwrap();
    let mut source = NonlinearSource::read(&script, logic, &original.symbols, &parent).unwrap();
    assert!(!source.check_interval_proof(&original, &proof, &parent.within_work(1)));
    assert!(parent.poll().is_ok());
    assert!(source.check_interval_proof(&original, &proof, &parent));
}

#[test]
fn nonlinear_interval_proposal_large_boolean_nodes_keep_the_existing_forward_refutation() {
    let script = format!(
        "(set-logic QF_NRA)(declare-const x Real)(assert (and (< (* x x) 0) {}))(check-sat)",
        vec!["true"; 512].join(" ")
    );
    let logic = RealSyntaxLogic::QfNra;
    let original = capture(&script, logic);
    let mut source = NonlinearSource::read(&script, logic, &original.symbols, &control()).unwrap();
    assert!(refutes(&mut source, &original, &control()));
}

#[test]
fn nonlinear_interval_proposal_replays_a_large_sign_proof_with_its_own_allowance() {
    for terms in [192, 224, 240, 512, 8192] {
        let mut script = String::from("(set-logic QF_NRA)");
        for id in 0..6 {
            write!(script, "(declare-const x{id} Real)").unwrap();
        }
        script.push_str("(assert (and");
        for id in 0..6 {
            write!(script, "(> x{id} 0)").unwrap();
        }
        script.push_str("(= (+");
        for term in 1..=terms {
            if term % 3usize.pow(6) == 0 {
                write!(script, " {term}").unwrap();
                continue;
            }
            write!(script, "(* {term}").unwrap();
            let mut powers = term;
            for id in 0..6 {
                for _ in 0..powers % 3 {
                    write!(script, " x{id}").unwrap();
                }
                powers /= 3;
            }
            script.push(')');
        }
        script.push_str(") 0)))(check-sat)");
        let original = capture(&script, RealSyntaxLogic::QfNra);
        let mut source = NonlinearSource::read(
            &script,
            RealSyntaxLogic::QfNra,
            &original.symbols,
            &control(),
        )
        .unwrap();
        let proof = propose(&original, &control().within_work(WORK)).expect("bounded sign proof");
        assert!(
            source.check_interval_proof(&original, &proof, &control().within_work(WORK),),
            "independent replay: {terms} terms"
        );
        assert!(refutes(&mut source, &original, &control()), "{terms} terms");
    }
}
