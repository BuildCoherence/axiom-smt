use super::*;
use crate::query::CheckLimits;

fn check(source: &str) -> Outcome {
    let mut script = super::tests::script(source, false);
    solve(
        &mut script,
        false,
        false,
        UnsatEvidenceLevel::Lemma,
        &Rc::new(CheckControl::new(&CheckLimits::default())),
    )
}

const DECLARATIONS: &str = "(declare-fun a () (Array Int Int))\
    (declare-fun b () (Array Int Int))(declare-fun c () (Array Int Int))\
    (declare-fun i () Int)(declare-fun j () Int)(declare-fun v () Int)";

#[test]
fn array_conditionals_are_checked_through_reads_equalities_and_macros() {
    use crate::script_route::Decision;
    for body in [
        "(assert p)(assert (distinct (select (ite p a b) i) (select a i)))",
        "(assert (not p))(assert (distinct (select (ite p a b) i) (select b i)))",
        "(assert p)(assert (not (= (ite p a b) a)))",
        "(assert (not p))(assert (not (= b (ite p a b))))",
        "(assert p)(assert (not (= (store (ite p a b) i v) (store a i v))))",
        "(define-fun get ((x (Array Int Int))) Int (select x i))\
         (assert p)(assert (distinct (get (ite p a b)) (select a i)))",
        "(define-fun get ((x Bool)) Int (select (ite x a b) i))\
         (assert (distinct (get true) (select a i)))",
    ] {
        let source = format!("{DECLARATIONS}(declare-const p Bool){body}");
        let (answer, driver) = super::super::tests::decide("QF_ALIA", &source);
        assert_eq!(answer, Decision::Unsat, "{body}: {:?}", driver.reason());
    }
    let source = format!(
        "{DECLARATIONS}(declare-const p Bool)\
        (assert p)(assert (distinct (select (ite p a b) i) (select b i)))"
    );
    let (answer, driver) = super::super::tests::decide("QF_ALIA", &source);
    assert_eq!(answer, Decision::Sat, "{:?}", driver.reason());
}

#[test]
fn array_conditionals_bound_cartesian_expansion_by_the_source_term() {
    use crate::script_route::{Decision, ScriptDriver};
    let mut declarations =
        String::from("(declare-const a (Array Int Int))(declare-const b (Array Int Int))");
    let arguments = "(Array Int Int) ".repeat(14);
    declarations.push_str(&format!("(declare-fun f ({arguments}) Int)"));
    let mut call = String::from("(f");
    for index in 0..14 {
        declarations.push_str(&format!("(declare-const p{index} Bool)"));
        call.push_str(&format!(" (ite p{index} a b)"));
    }
    call.push(')');
    for padding in [0, 256] {
        let mut source = declarations.clone();
        for index in 0..padding {
            source.push_str(&format!("(declare-const unused{index} Int)"));
        }
        source.push_str(&format!("(assert (= {call} 0))"));
        let (answer, driver) = super::super::tests::decide("QF_AUFLIA", &source);
        assert_eq!(answer, Decision::Unknown);
        assert!(driver
            .reason()
            .unwrap()
            .contains("array conditional expansion budget"));
        assert!(!driver.has_model());
    }
}

#[test]
fn elementary_array_paths_refute_conflicting_reads() {
    for assertions in [
        "(assert (distinct (select (store a i v) i) v))",
        "(assert (= i j))(assert (distinct (select (store a i v) j) v))",
        "(assert (distinct i j))\
            (assert (distinct (select (store a i v) j) (select a j)))",
        "(assert (= b (store a i v)))(assert (distinct i j))\
            (assert (distinct (select a j) (select b j)))",
        "(assert (= a b))(assert (= b c))\
            (assert (distinct (select a i) (select c i)))",
        "(assert (= a b))(assert (= b c))(assert (= i j))\
            (assert (distinct (select a i) (select c j)))",
        "(assert (= a b))(assert (= b c))(assert (not (= a c)))",
        "(assert (= b (store a i (select a i))))(assert (not (= a b)))",
    ] {
        let answer = check(&format!("{DECLARATIONS}{assertions}"));
        match answer {
            Outcome::Unsat(level) => {
                assert!(level.satisfies(UnsatEvidenceLevel::Lemma));
            }
            Outcome::Unknown(reason) => panic!("{assertions}: {reason}"),
            Outcome::Sat(_) => panic!("{assertions}: sat"),
        }
    }
}

#[test]
fn array_path_conditions_preserve_satisfiable_models() {
    for assertions in [
        "(assert (distinct i j))(assert (distinct (select (store a i v) j) v))",
        "(assert (= i j))(assert (distinct (select (store a i v) j) (select a j)))",
        "(assert (= a b))(assert (distinct (select a i) (select c i)))",
        "(assert (not (= a b)))(assert (= (select a i) (select b i)))",
        "(assert (not (= b a)))(assert (= (select a i) (select b i)))",
        "(assert (= a (store b i 1)))(assert (= (select a j) 0))",
        "(assert (= b a))(assert (= (select a i) 0))(assert (= (select b j) 1))",
        "(assert (= b (store a i 1)))(assert (= (select a j) 1))(assert (not (= b a)))",
    ] {
        let answer = check(&format!("{DECLARATIONS}{assertions}"));
        let model = match answer {
            Outcome::Sat(model) => model,
            Outcome::Unknown(reason) => panic!("{assertions}: {reason}"),
            Outcome::Unsat(level) => panic!("{assertions}: {level:?}"),
        };
        let printed = super::super::model::print(
            &super::tests::script(&format!("{DECLARATIONS}{assertions}"), false),
            &model,
        )
        .unwrap();
        let mut reader = FormReader::new("test");
        reader
            .feed(format!("{DECLARATIONS}{assertions}").as_bytes())
            .unwrap();
        reader.finish();
        let mut commands = Vec::new();
        while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
            commands.push(form.to_sexpr());
        }
        super::super::judge::judge(&commands.iter().collect::<Vec<_>>(), &printed).unwrap();
    }
}

const BOOL_DECLARATIONS: &str = "(declare-fun a () (Array Int Bool))\
    (declare-fun b () (Array Int Bool))(declare-fun c () (Array Int Bool))\
    (declare-fun i () Int)(declare-fun j () Int)";

#[test]
fn boolean_element_paths_refute_conflicting_reads() {
    for assertions in [
        // Read over write, hit: the stored value cannot differ from itself.
        "(assert (distinct (select (store a i true) i) true))",
        "(assert (= i j))(assert (distinct (select (store a i false) j) false))",
        // Read over write, miss: the base's value is unchanged.
        "(assert (distinct i j))\
            (assert (distinct (select (store a i true) j) (select a j)))",
        "(assert (= b (store a i true)))(assert (distinct i j))\
            (assert (distinct (select a j) (select b j)))",
        // Read congruence over asserted-true array equalities.
        "(assert (= a b))(assert (= b c))\
            (assert (distinct (select a i) (select c i)))",
        "(assert (= a b))(assert (= b c))(assert (= i j))\
            (assert (distinct (select a i) (select c j)))",
        // Array equalities cannot contradict each other.
        "(assert (= a b))(assert (= b c))(assert (not (= a c)))",
        // A store that writes the read value back changes nothing.
        "(assert (= b (store a i (select a i))))(assert (not (= a b)))",
    ] {
        let answer = check(&format!("{BOOL_DECLARATIONS}{assertions}"));
        match answer {
            Outcome::Unsat(level) => {
                assert!(level.satisfies(UnsatEvidenceLevel::Lemma));
            }
            Outcome::Unknown(reason) => panic!("{assertions}: {reason}"),
            Outcome::Sat(_) => panic!("{assertions}: sat"),
        }
    }
}

#[test]
fn boolean_element_path_conditions_preserve_satisfiable_models() {
    for assertions in [
        // The miss keeps the base's value, which may differ from the stored one.
        "(assert (distinct i j))(assert (= (select (store a i true) j) false))",
        "(assert (= i j))(assert (= (select (store a i true) j) true))",
        // The equal class shares reads; the third array may differ.
        "(assert (= a b))(assert (distinct (select a i) (select c i)))",
        // Extensionality: a witness index separates the two arrays.
        "(assert (not (= a b)))(assert (= (select a i) (select b i)))",
        // The store changes one index only.
        "(assert (= a (store b i true)))(assert (= (select a j) false))",
        "(assert (= b (store a i true)))(assert (= (select a j) true))(assert (not (= b a)))",
    ] {
        let answer = check(&format!("{BOOL_DECLARATIONS}{assertions}"));
        let model = match answer {
            Outcome::Sat(model) => model,
            Outcome::Unknown(reason) => panic!("{assertions}: {reason}"),
            Outcome::Unsat(level) => panic!("{assertions}: {level:?}"),
        };
        let printed = super::super::model::print(
            &super::tests::script(&format!("{BOOL_DECLARATIONS}{assertions}"), false),
            &model,
        )
        .unwrap();
        let mut reader = FormReader::new("test");
        reader
            .feed(format!("{BOOL_DECLARATIONS}{assertions}").as_bytes())
            .unwrap();
        reader.finish();
        let mut commands = Vec::new();
        while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
            commands.push(form.to_sexpr());
        }
        super::super::judge::judge(&commands.iter().collect::<Vec<_>>(), &printed).unwrap();
    }
}

#[test]
fn repeated_array_witnesses_keep_one_registry() {
    let mut script = super::tests::script(DECLARATIONS, false);
    let a = script.arena.intern(
        Node::Var("a".into()),
        Sort::Array(Box::new(Sort::Int), Box::new(Sort::Int)),
    );
    let b = script.arena.intern(
        Node::Var("b".into()),
        Sort::Array(Box::new(Sort::Int), Box::new(Sort::Int)),
    );
    let c = script.arena.intern(
        Node::Var("c".into()),
        Sort::Array(Box::new(Sort::Int), Box::new(Sort::Int)),
    );
    let abstraction = Abstraction::new(&script, &[a, b, c]);
    let mut witnesses = kernel::Witnesses::default();
    let mut finder = Finder {
        script: &mut script,
        abstraction: &abstraction,
        vals: &[],
        lemmas: Vec::new(),
        records: Vec::new(),
        requested: HashSet::new(),
        witnesses: &mut witnesses,
        arrays: Arrays::default(),
    };
    let first = finder.extensionality(a, b).unwrap();
    assert_eq!(finder.extensionality(b, a).unwrap(), first);
    let second = finder.extensionality(a, c).unwrap();
    assert_ne!(first, second);
    assert_eq!(finder.records.len(), 2);
    let records = finder.records.clone();
    let mut terms = Terms {
        arena: &mut script.arena,
        functions: &script.functions,
    };
    let mut replay = kernel::Witnesses::default();
    let lemmas = records
        .iter()
        .flat_map(|&record| kernel::derive(&mut terms, &mut replay, record).unwrap())
        .collect::<Vec<_>>();
    kernel::admit(&mut terms, &records, &lemmas).unwrap();
}

#[test]
fn one_read_path_batch_refutes_a_transitive_conflict() {
    let mut script = super::tests::script(
        &format!(
            "{DECLARATIONS}\
        (assert (= a b))(assert (= b c))(assert (= i j))\
        (assert (not (= a c)))(assert (distinct (select a i) (select c j)))"
        ),
        false,
    );
    let var = |name: &str| script.arena.lookup(&Node::Var(name.into())).unwrap();
    let (a, b, c, i, j) = (var("a"), var("b"), var("c"), var("i"), var("j"));
    let ab = script.arena.equal(a, b);
    let bc = script.arena.equal(b, c);
    let left = script.arena.app("select", vec![a, i], Sort::Int);
    let right = script.arena.app("select", vec![c, j], Sort::Int);
    let abstraction = Abstraction::new(&script, &script.roots);
    let mut arrays = Arrays::default();
    arrays.union(a, b);
    arrays.union(b, c);
    arrays.edges.insert(a, vec![(b, ab)]);
    arrays.edges.insert(b, vec![(a, ab), (c, bc)]);
    arrays.edges.insert(c, vec![(b, bc)]);
    let mut witnesses = kernel::Witnesses::default();
    let mut finder = Finder {
        script: &mut script,
        abstraction: &abstraction,
        vals: &[],
        lemmas: Vec::new(),
        records: Vec::new(),
        requested: HashSet::new(),
        witnesses: &mut witnesses,
        arrays,
    };
    let read = |origin, index, arrived, value| Read {
        origin,
        index,
        arrived,
        at: Rational::new(),
        value: Read2::Scalar(Value::Number(Rational::from(value))),
        path: Vec::new(),
    };
    finder
        .read_conflict(&read(left, i, a, 0), &read(right, j, c, 1))
        .unwrap();
    let records = finder.records;
    let mut terms = Terms {
        arena: &mut script.arena,
        functions: &script.functions,
    };
    let lemmas = records
        .iter()
        .flat_map(|&record| kernel::derive(&mut terms, &mut witnesses, record).unwrap())
        .collect::<Vec<_>>();
    let roots = script
        .roots
        .iter()
        .chain(&lemmas)
        .copied()
        .collect::<Vec<_>>();
    let text = Abstraction::new(&script, &roots)
        .print(&script, &roots, false)
        .unwrap();
    let required = UnsatEvidenceLevel::Lemma;
    let control = Rc::new(CheckControl::new(&CheckLimits::default()));
    match decide(
        &mut script,
        &text,
        false,
        Some(Refinement {
            records: &records,
            lemmas: &lemmas,
            required,
        }),
        &control,
    ) {
        Err(Outcome::Unsat(level)) => assert!(level.satisfies(required)),
        Err(Outcome::Unknown(reason)) => panic!("{reason}"),
        _ => panic!("the conflicting reads were not refuted"),
    }
}

#[test]
fn reversed_array_equalities_have_checked_refutations() {
    for assertions in [
        "(assert (= b a))(assert (distinct (select a i) (select b i)))",
        "(assert (= a b))(assert (not (= b a)))",
        "(assert (= b a))(assert (not (= a b)))",
        "(assert (= b a))(assert (= c b))(assert (not (= a c)))",
        "(assert (= b (store a i (select a i))))(assert (not (= b a)))",
    ] {
        match check(&format!("{DECLARATIONS}{assertions}")) {
            Outcome::Unsat(level) => assert!(level.satisfies(UnsatEvidenceLevel::Lemma)),
            Outcome::Unknown(reason) => panic!("{assertions}: {reason}"),
            Outcome::Sat(_) => panic!("{assertions}: sat"),
        }
    }
}

#[test]
fn reflexive_array_refutations_keep_the_existing_unknown() {
    assert!(matches!(
        check(&format!("{DECLARATIONS}(assert (not (= a a)))")),
        Outcome::Unknown(_)
    ));
}

#[test]
fn array_replay_refuses_an_altered_clause() {
    fn change(script: &mut Script, _: &mut String, lemmas: &mut [Id]) {
        if let Some(first) = lemmas.first_mut() {
            *first = script.arena.intern(Node::Bool(true), Sort::Bool);
        }
    }
    let source = format!("{DECLARATIONS}(assert (distinct (select (store a i v) i) v))");
    assert!(matches!(check(&source), Outcome::Unsat(_)));
    tamper::set(Some(change));
    let answer = check(&source);
    tamper::set(None);
    assert!(matches!(answer, Outcome::Unknown(_)));
}

fn array_variables(script: &mut Script) -> [Id; 3] {
    ["a", "b", "c"].map(|name| {
        script.arena.intern(
            Node::Var(name.into()),
            Sort::Array(Box::new(Sort::Int), Box::new(Sort::Int)),
        )
    })
}

#[test]
fn array_orientation_derives_exactly_two_ordered_clauses_without_a_witness() {
    let mut script = super::tests::script(DECLARATIONS, false);
    let [a, b, c] = array_variables(&mut script);
    let equality = script.arena.bool_app("=", vec![b, a]);
    let canonical = script.arena.equal(a, b);
    let golden = vec![
        script.arena.implies(vec![equality], canonical),
        script.arena.implies(vec![canonical], equality),
    ];
    let other = script.arena.intern(Node::Bool(true), Sort::Bool);
    let record = LemmaRecord::ArrayEqualityOrientation { equality };
    let mut terms = Terms {
        arena: &mut script.arena,
        functions: &script.functions,
    };
    let mut witnesses = kernel::Witnesses::default();
    assert_eq!(
        kernel::derive(&mut terms, &mut witnesses, record).unwrap(),
        golden
    );
    assert_eq!(witnesses.number(&terms, a, c).unwrap(), 0);
    witnesses.audit(&terms).unwrap();
    kernel::admit(&mut terms, &[record], &golden).unwrap();
    for clauses in [
        vec![],
        vec![golden[0]],
        vec![golden[1], golden[0]],
        vec![golden[0], golden[1], golden[0]],
        vec![other, golden[1]],
    ] {
        assert!(kernel::admit(&mut terms, &[record], &clauses).is_err());
    }
}

#[test]
fn array_orientation_refuses_a_declared_array_predicate() {
    let mut script = super::tests::script(
        &format!(
            "{DECLARATIONS}(declare-fun p ((Array Int Int) (Array Int Int)) Bool)\
         (assert (p b a))(assert (not (= a b)))"
        ),
        false,
    );
    let equality = script.roots[0];
    let mut terms = Terms {
        arena: &mut script.arena,
        functions: &script.functions,
    };
    assert_eq!(
        kernel::derive(
            &mut terms,
            &mut kernel::Witnesses::default(),
            LemmaRecord::ArrayEqualityOrientation { equality }
        ),
        Err(kernel::LemmaRefusal::NotAnArrayEquality(equality)),
    );
}

#[test]
fn array_orientation_checks_exact_arity_in_the_kernel() {
    let mut script = super::tests::script(
        &format!("{DECLARATIONS}(assert (= b c))(assert (not (= c b a)))"),
        false,
    );
    let (Node::App(_, arguments), _) = script.arena.get(script.roots[1]).unwrap() else {
        panic!("a negation")
    };
    let equality = arguments[0];
    let mut terms = Terms {
        arena: &mut script.arena,
        functions: &script.functions,
    };
    assert_eq!(terms.array_equality(equality).unwrap().len(), 3);
    assert_eq!(
        kernel::derive(
            &mut terms,
            &mut kernel::Witnesses::default(),
            LemmaRecord::ArrayEqualityOrientation { equality }
        ),
        Err(kernel::LemmaRefusal::Arity),
    );
}

#[test]
fn array_orientation_refuses_unchecked_nodes_and_other_sorts() {
    let mut script = super::tests::script(DECLARATIONS, false);
    let [a, b, _] = array_variables(&mut script);
    let i = script.arena.intern(Node::Var("i".into()), Sort::Int);
    let j = script.arena.intern(Node::Var("j".into()), Sort::Int);
    let nested = script.arena.intern(
        Node::Var("nested".into()),
        Sort::Array(
            Box::new(Sort::Int),
            Box::new(Sort::Array(Box::new(Sort::Int), Box::new(Sort::Int))),
        ),
    );
    let bad = [
        u32::MAX,
        script.arena.intern(Node::Bool(true), Sort::Bool),
        script.arena.bool_app("distinct", vec![b, a]),
        script.arena.bool_app("=", vec![j, i]),
        script.arena.bool_app("=", vec![nested, a]),
        script.arena.bool_app("=", vec![u32::MAX, a]),
        script.arena.bool_app("=", vec![]),
        script.arena.app("=", vec![b, a], Sort::Int),
        script.arena.intern(
            Node::App(super::super::term::Head::Indexed("=".into()), vec![b, a]),
            Sort::Bool,
        ),
    ];
    let canonical = script.arena.equal(a, b);
    let reflexive = script.arena.equal(a, a);
    let unary = script.arena.bool_app("=", vec![a]);
    let mut terms = Terms {
        arena: &mut script.arena,
        functions: &script.functions,
    };
    for equality in bad {
        assert_eq!(
            kernel::derive(
                &mut terms,
                &mut kernel::Witnesses::default(),
                LemmaRecord::ArrayEqualityOrientation { equality }
            ),
            Err(kernel::LemmaRefusal::NotAnArrayEquality(equality)),
        );
    }
    for equality in [canonical, reflexive] {
        assert_eq!(
            kernel::derive(
                &mut terms,
                &mut kernel::Witnesses::default(),
                LemmaRecord::ArrayEqualityOrientation { equality }
            ),
            Err(kernel::LemmaRefusal::Identical),
        );
    }
    assert_eq!(
        kernel::derive(
            &mut terms,
            &mut kernel::Witnesses::default(),
            LemmaRecord::ArrayEqualityOrientation { equality: unary }
        ),
        Err(kernel::LemmaRefusal::Arity),
    );
}

#[test]
fn a_declared_equality_symbol_cannot_authorize_array_orientation() {
    let mut script = super::tests::script(DECLARATIONS, false);
    let [a, b, _] = array_variables(&mut script);
    let equality = script.arena.bool_app("=", vec![b, a]);
    let sort = script.arena.sort(a).clone();
    script.functions.insert(
        "=".into(),
        super::super::term::Signature {
            arguments: vec![sort.clone(), sort],
            result: Sort::Bool,
        },
    );
    let mut terms = Terms {
        arena: &mut script.arena,
        functions: &script.functions,
    };
    assert_eq!(
        kernel::derive(
            &mut terms,
            &mut kernel::Witnesses::default(),
            LemmaRecord::ArrayEqualityOrientation { equality }
        ),
        Err(kernel::LemmaRefusal::NotAnArrayEquality(equality)),
    );
}

#[test]
fn reversed_array_replay_needs_the_orientation_record() {
    let mut script = super::tests::script(
        &format!("{DECLARATIONS}(assert (= b a))(assert (not (= a b)))"),
        false,
    );
    let equality = script.roots[0];
    let control = Rc::new(CheckControl::new(&CheckLimits::default()));
    assert_eq!(replay(&mut script, &[], false, &control), None);
    assert_eq!(
        replay(
            &mut script,
            &[LemmaRecord::ArrayEqualityOrientation { equality }],
            false,
            &control
        ),
        Some(UnsatEvidenceLevel::Lemma)
    );
}

#[test]
fn nested_array_paths_need_a_scalar_witness_projection() {
    let mut script = super::tests::script(
        "(declare-fun a () (Array Int (Array Int Int)))\
         (declare-fun b () (Array Int (Array Int Int)))\
         (declare-fun c () (Array Int (Array Int Int)))\
         (assert (= a b))(assert (= b c))(assert (not (= a c)))",
        false,
    );
    let [a, b, c] =
        ["a", "b", "c"].map(|name| script.arena.lookup(&Node::Var(name.into())).unwrap());
    let mut witnesses = kernel::Witnesses::default();
    let mut terms = Terms {
        arena: &mut script.arena,
        functions: &script.functions,
    };
    let outer_number = witnesses.number(&terms, a, c).unwrap();
    let outer_index = terms.witness(outer_number);
    let [at_a, at_b, at_c] = [a, b, c].map(|array| terms.read(array, outer_index));
    let mut records = vec![
        LemmaRecord::Extensionality { left: a, right: c },
        LemmaRecord::ReadCongruence {
            first: at_a,
            second: at_b,
        },
        LemmaRecord::ReadCongruence {
            first: at_b,
            second: at_c,
        },
    ];
    let control = Rc::new(CheckControl::new(&CheckLimits::default()));
    assert_eq!(replay(&mut script, &records, false, &control), None);
    let mut terms = Terms {
        arena: &mut script.arena,
        functions: &script.functions,
    };
    let inner_number = witnesses.number(&terms, at_a, at_c).unwrap();
    let inner_index = terms.witness(inner_number);
    let [at_at_a, at_at_b, at_at_c] =
        [at_a, at_b, at_c].map(|array| terms.read(array, inner_index));
    records.extend([
        LemmaRecord::Extensionality {
            left: at_a,
            right: at_c,
        },
        LemmaRecord::ReadCongruence {
            first: at_at_a,
            second: at_at_b,
        },
        LemmaRecord::ReadCongruence {
            first: at_at_b,
            second: at_at_c,
        },
    ]);
    assert_eq!(
        replay(&mut script, &records, false, &control),
        Some(UnsatEvidenceLevel::Lemma)
    );
    records.swap(0, 3);
    assert_eq!(replay(&mut script, &records, false, &control), None);
}

const NESTED_DECLARATIONS: &str = "(declare-fun a () (Array Int (Array Int Int)))\
    (declare-fun b () (Array Int (Array Int Int)))\
    (declare-fun c () (Array Int (Array Int Int)))\
    (declare-fun u () (Array Int Int))\
    (declare-fun i () Int)(declare-fun j () Int)";

#[test]
fn nested_array_paths_have_checked_refutations() {
    for assertions in [
        "(assert (= a b))(assert (= b c))(assert (not (= a c)))",
        "(assert (= b a))(assert (= c b))(assert (not (= a c)))",
        "(assert (= a b))(assert (= b c))(assert (= i j))\
         (assert (not (= (select a i) (select c j))))",
        "(assert (= b (store a i u)))(assert (= i j))\
         (assert (not (= (select b j) u)))",
        "(assert (= b (store a i u)))(assert (distinct i j))\
         (assert (not (= (select a j) (select b j))))",
    ] {
        match check(&format!("{NESTED_DECLARATIONS}{assertions}")) {
            Outcome::Unsat(level) => assert!(level.satisfies(UnsatEvidenceLevel::Lemma)),
            Outcome::Unknown(reason) => panic!("{assertions}: {reason}"),
            Outcome::Sat(_) => panic!("{assertions}: sat"),
        }
    }
}

#[test]
fn nested_array_projection_keeps_its_record_bound_and_registry() {
    let mut script = super::tests::script(
        &format!("{NESTED_DECLARATIONS}(assert (= a b))(assert (= b c))(assert (not (= a c)))"),
        false,
    );
    let [a, b, c] =
        ["a", "b", "c"].map(|name| script.arena.lookup(&Node::Var(name.into())).unwrap());
    let abstraction = Abstraction::new(&script, &script.roots);
    let mut witnesses = kernel::Witnesses::default();
    let mut finder = Finder {
        script: &mut script,
        abstraction: &abstraction,
        vals: &[],
        lemmas: Vec::new(),
        records: Vec::new(),
        requested: HashSet::new(),
        witnesses: &mut witnesses,
        arrays: Arrays::default(),
    };
    let path = vec![[a, b], [b, b], [b, c]];
    finder.lemmas.resize(finder.lemma_limit(), a);
    assert_eq!(
        finder.close_array_path(a, c, path.clone()),
        Err("array lemma work bound".into())
    );
    assert!(finder.records.is_empty());
    finder.lemmas.clear();
    finder.close_array_path(a, c, path.clone()).unwrap();
    assert_eq!(finder.records.len(), 6);
    let records = finder.records.clone();
    finder.close_array_path(a, c, path).unwrap();
    assert_eq!(finder.records, records);
    let control = Rc::new(CheckControl::new(&CheckLimits::default()));
    assert_eq!(
        replay(&mut script, &records, false, &control),
        Some(UnsatEvidenceLevel::Lemma)
    );
}

#[test]
fn array_orientation_obeys_the_record_limit_and_deduplicates() {
    let mut script = super::tests::script(DECLARATIONS, false);
    let [a, b, c] = array_variables(&mut script);
    let canonical = script.arena.equal(a, b);
    let reversed = script.arena.bool_app("=", vec![b, a]);
    let second = script.arena.bool_app("=", vec![c, b]);
    let abstraction = Abstraction::new(&script, &[canonical, reversed, second]);
    let mut witnesses = kernel::Witnesses::default();
    let mut finder = Finder {
        script: &mut script,
        abstraction: &abstraction,
        vals: &[],
        lemmas: Vec::new(),
        records: Vec::new(),
        requested: HashSet::new(),
        witnesses: &mut witnesses,
        arrays: Arrays::default(),
    };
    assert!(finder.orient_equality(u32::MAX).is_err());
    finder.orient_equality(canonical).unwrap();
    assert!(finder.records.is_empty());
    finder.orient_equality(reversed).unwrap();
    finder.orient_equality(reversed).unwrap();
    assert_eq!(
        finder.records,
        [LemmaRecord::ArrayEqualityOrientation { equality: reversed }]
    );
    let remaining = finder.lemma_limit() - finder.records.len();
    finder.lemmas.resize(remaining, canonical);
    finder.orient_equality(reversed).unwrap();
    assert_eq!(
        finder.orient_equality(second),
        Err("array lemma work bound".into())
    );
    assert_eq!(finder.records.len(), 1);
}

struct ScalarTerms;

impl LemmaTerms for ScalarTerms {
    fn application(&self, _: u32) -> Option<(&str, &[u32])> {
        None
    }
    fn is_boolean(&self, _: u32) -> bool {
        false
    }
    fn equality(&mut self, _: u32, _: u32) -> u32 {
        unreachable!()
    }
    fn implication(&mut self, _: Vec<u32>, _: u32) -> u32 {
        unreachable!()
    }
    fn negation(&mut self, _: u32) -> u32 {
        unreachable!()
    }
    fn store(&self, _: u32) -> Option<(u32, u32, u32)> {
        None
    }
    fn select(&self, _: u32) -> Option<(u32, u32)> {
        None
    }
    fn is_array(&self, _: u32) -> bool {
        false
    }
    fn read(&mut self, _: u32, _: u32) -> u32 {
        unreachable!()
    }
    fn witness(&mut self, _: u32) -> u32 {
        unreachable!()
    }
    fn witnesses_in(&self, _: u32) -> Vec<u32> {
        Vec::new()
    }
}

#[test]
fn scalar_term_adapters_refuse_array_orientation_by_default() {
    assert_eq!(
        kernel::derive(
            &mut ScalarTerms,
            &mut kernel::Witnesses::default(),
            LemmaRecord::ArrayEqualityOrientation { equality: 0 }
        ),
        Err(kernel::LemmaRefusal::NotAnArrayEquality(0)),
    );
}
