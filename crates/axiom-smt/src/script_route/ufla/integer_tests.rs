use super::*;
use crate::query::CheckLimits;

#[test]
fn integer_lemma_policy_refuses_trusted_and_absent_evidence() {
    for level in [None, Some(UnsatEvidenceLevel::Trusted)] {
        assert!(
            matches!(admitted_answer(ScriptAnswer::Unsat, None, level, UnsatEvidenceLevel::Lemma),
            Err(Outcome::Unknown(reason)) if reason == REFUTED)
        );
    }
    assert!(matches!(
        admitted_answer(
            ScriptAnswer::Unsat,
            None,
            Some(UnsatEvidenceLevel::Trusted),
            UnsatEvidenceLevel::Trusted
        ),
        Err(Outcome::Unsat(UnsatEvidenceLevel::Trusted))
    ));
    assert!(matches!(
        admitted_answer(
            ScriptAnswer::Unsat,
            None,
            Some(UnsatEvidenceLevel::Lemma),
            UnsatEvidenceLevel::Lemma
        ),
        Err(Outcome::Unsat(UnsatEvidenceLevel::Lemma))
    ));
}

#[test]
fn integer_finder_candidate_requests_the_scalar_or_boolean_congruence_record() {
    for boolean in [false, true] {
        let (sort, roots) = if boolean {
            ("Bool", "(assert (f x))(assert (not (f y)))")
        } else {
            ("Int", "(assert (distinct (f x) (f y)))")
        };
        let source = format!("(declare-fun x () Int)(declare-fun y () Int)(declare-fun f (Int) {sort})(assert (= x y)){roots}");
        let mut script = super::tests::script(&source, false);
        let abstraction = Abstraction::new(&script, &script.roots);
        let apps: Vec<Id> = (0..script.arena.len() as Id)
            .filter(|&id| matches!(script.arena.node(id), Node::App(head, _) if head == "f"))
            .collect();
        assert_eq!(apps.len(), 2);
        let mut nodes: Vec<Option<Value>> = vec![None; script.arena.len()];
        let mut constants = HashMap::new();
        for id in 0..script.arena.len() as Id {
            let value = match script.arena.node(id) {
                Node::Var(name) => {
                    let value = Value::Number(Rational::from(0));
                    constants.insert(name.clone(), value.clone());
                    value
                }
                Node::App(head, _) if head == "f" => {
                    if boolean {
                        Value::Bool(id == apps[0])
                    } else {
                        Value::Number(Rational::from(i32::from(id != apps[0])))
                    }
                }
                Node::App(head, args) => {
                    let values: Vec<_> = args
                        .iter()
                        .map(|&id| nodes[id as usize].as_ref().unwrap())
                        .collect();
                    builtin(head, &values).unwrap()
                }
                other => panic!("unexpected candidate node {other:?}"),
            };
            nodes[id as usize] = Some(value);
        }
        for &root in &script.roots {
            assert_eq!(nodes[root as usize], Some(Value::Bool(true)));
        }
        let mut witnesses = kernel::Witnesses::default();
        let mut finder = Finder {
            script: &mut script,
            abstraction: &abstraction,
            vals: &nodes,
            lemmas: Vec::new(),
            records: Vec::new(),
            requested: HashSet::new(),
            witnesses: &mut witnesses,
            arrays: Arrays::default(),
        };
        assert!(finder.run(&constants).unwrap().is_none());
        let record = LemmaRecord::Congruence {
            first: apps[0],
            second: apps[1],
        };
        assert_eq!(finder.records, [record]);
        assert!(finder.lemmas.is_empty());
        let Node::App(_, args0) = script.arena.node(apps[0]).clone() else {
            unreachable!()
        };
        let Node::App(_, args1) = script.arena.node(apps[1]).clone() else {
            unreachable!()
        };
        let premise = script.arena.intern(
            Node::App(
                "=".into(),
                vec![args0[0].min(args1[0]), args0[0].max(args1[0])],
            ),
            Sort::Bool,
        );
        let golden = if boolean {
            let forward = script
                .arena
                .intern(Node::App("=>".into(), vec![apps[0], apps[1]]), Sort::Bool);
            let backward = script
                .arena
                .intern(Node::App("=>".into(), vec![apps[1], apps[0]]), Sort::Bool);
            vec![
                script
                    .arena
                    .intern(Node::App("=>".into(), vec![premise, forward]), Sort::Bool),
                script
                    .arena
                    .intern(Node::App("=>".into(), vec![premise, backward]), Sort::Bool),
            ]
        } else {
            let conclusion = script
                .arena
                .intern(Node::App("=".into(), vec![apps[0], apps[1]]), Sort::Bool);
            vec![script.arena.intern(
                Node::App("=>".into(), vec![premise, conclusion]),
                Sort::Bool,
            )]
        };
        let mut terms = Terms {
            arena: &mut script.arena,
            functions: &script.functions,
        };
        assert_eq!(
            kernel::derive(&mut terms, &mut kernel::Witnesses::default(), record).unwrap(),
            golden
        );
        assert!(kernel::admit(&mut terms, &[record], &golden).is_ok());
        assert!(kernel::admit(&mut terms, &[record], &[]).is_err());
    }
}

#[test]
fn integer_publication_requires_the_earned_evidence_level() {
    let source = "(declare-fun x () Int)(declare-fun y () Int)(declare-fun f (Int) Int)(assert (= x y))(assert (distinct (f x) (f y)))";
    for required in [UnsatEvidenceLevel::Trusted, UnsatEvidenceLevel::Lemma] {
        let mut script = super::tests::script(source, false);
        assert!(
            matches!(solve(&mut script, false, false, required, &Rc::new(CheckControl::new(&CheckLimits::default()))),
            Outcome::Unsat(level) if level.satisfies(required))
        );
    }
    let mut script = super::tests::script(source, false);
    assert!(
        matches!(solve(&mut script, false, false, UnsatEvidenceLevel::Full, &Rc::new(CheckControl::new(&CheckLimits::default()))),
        Outcome::Unknown(reason) if reason == REFUTED)
    );
}

#[test]
fn integer_sat_controls_preserve_function_argument_scale_and_position() {
    for source in [
        "(declare-fun x () Int)(declare-fun f (Int) Int)(assert (= x 1))(assert (distinct (f x) (f (* 2 x))))",
        "(declare-fun f (Int Int) Int)(assert (distinct (f 0 1) (f 1 0)))",
        "(declare-fun x () Int)(declare-fun y () Int)(declare-fun f (Int) Int)(assert (= (+ x 1) y))(assert (distinct (f x) (f y)))",
        "(declare-fun x () Int)(declare-fun f (Int) Int)(assert (= x 4))(assert (= (f (div x 2)) 7))",
    ] {
        let (decision, driver) = super::super::tests::decide("QF_UFLIA", source);
        assert_eq!(decision, crate::script_route::Decision::Sat, "{source}: {:?}", driver.reason());
    }
}
