use super::*;
use crate::certify::real_eval::{RealRational, RealRoot};
use crate::elaboration::real_syntax::file_driver::{read_events, PreparedEvent};
use crate::elaboration::real_syntax::int_lowering::{Failure, Lowered, Meter, RowSource};
use crate::elaboration::real_syntax::lowering::binding::integer::bind_search_view;
use crate::elaboration::real_syntax::lowering::binding::ReadSide;
use crate::elaboration::real_syntax::lowering::pipe::read_integer;
use crate::elaboration::real_syntax::RealSyntaxLogic;
use crate::engine::lra::atoms::{Expression, Relation};
use crate::engine::sat::SolveResult;
use crate::engine::theory::lra::problem::{InputAtom, Node, Problem};
use crate::query::{CancellationToken, CheckLimits};

fn control() -> CheckControl {
    CheckControl::new(&CheckLimits::default())
}

fn script(body: &str) -> String {
    format!(
        "(set-logic QF_LIA)(declare-const x Int)(declare-const y Int)\
         (declare-const b Bool)(declare-const c Bool){body}(check-sat)"
    )
}

fn read(text: &str) -> Parsed {
    read_integer(&mut text.as_bytes(), &control(), RealSyntaxLogic::QfLia).unwrap()
}

fn originals(text: &str) -> Originals {
    let control = control();
    let mut meter = Meter {
        control: &control,
        used: 0,
        bound: usize::MAX,
        bits: usize::MAX,
    };
    let mut originals = Originals::new();
    let events = read_events(
        &mut text.as_bytes(),
        "typed-binding-test",
        RealSyntaxLogic::QfLia,
        &control,
        usize::MAX,
        |event, env, definitions| {
            if let PreparedEvent::Assertion { ordinal, graph } = event {
                originals.append(&graph, &definitions.graph, env, ordinal, &mut meter)?;
            }
            Ok::<(), Failure>(())
        },
    );
    assert!(events.result.is_ok());
    originals
}

fn imported(parsed: &Parsed, originals: &Originals) -> Result<Vec<Id>, Unbound> {
    roots(parsed, originals, &mut Store::default(), &control())
}

#[test]
fn typed_integer_terms_match_the_independent_source_reader() {
    for body in [
        "(assert (= (+ x (* 2 y) (- x) (- x y 1)) 7))",
        "(assert (< (div x 3) (mod y 2) (abs (- y 1))))",
        "(assert (= (ite b x y) 2))(assert (>= x y))(assert (> x y))",
        "(assert (= (ite b c false) (not c)))(assert (distinct x y 1))",
        "(assert (and b (or b c) (xor b c) (=> b c)))",
        "(define-fun f ((a Int)) Int (ite b a 2))(assert (! (let ((q (f 3))) (= q (f 1))) :named n))",
    ] {
        let text = script(body);
        let parsed = read(&text);
        let originals = originals(&text);
        let mut store = Store::default();
        let actual = roots(&parsed, &originals, &mut store, &control()).unwrap();
        let mut reader = ReadSide::new(&parsed);
        for (form, actual) in parsed.forms.iter().zip(actual) {
            assert_eq!(
                reader.read(&mut store, &control(), form).unwrap(),
                Value::Form(actual)
            );
        }
    }
}

#[test]
fn typed_import_rejects_bad_sorts_arities_indices_and_nonintegral_constants() {
    let text = script("(assert (= (ite b 1 2) 1))");
    let parsed = read(&text);
    let mut terms = originals(&text);
    assert!(imported(&parsed, &terms).is_ok());
    let variable = terms
        .nodes
        .iter()
        .position(|n| matches!(n.kind, K::Variable(_)))
        .unwrap();
    terms.nodes[variable].sort = RealSort::Int;
    assert!(imported(&parsed, &terms).is_err());

    let mut terms = originals(&text);
    let ite = terms.nodes.iter().position(|n| n.kind == K::Itte).unwrap();
    terms.nodes[ite].args = vec![terms.nodes[ite].args[0]].into();
    assert!(imported(&parsed, &terms).is_err());

    let mut terms = originals(&text);
    let root = terms.roots[0].node as usize;
    terms.nodes[root].args[0] = u32::MAX;
    assert!(imported(&parsed, &terms).is_err());

    let mut terms = originals(&text);
    let numeral = terms
        .nodes
        .iter()
        .position(|n| n.kind == K::IntNumeral)
        .unwrap();
    terms.nodes[numeral].constant = Some(RealRational::from_parts(1.into(), 2.into()));
    assert!(imported(&parsed, &terms).is_err());

    let mut terms = originals(&text);
    terms.symbols[0].name = "retired".into();
    assert!(imported(&parsed, &terms).is_err());
}

fn q(value: i32) -> ExactRational {
    ExactRational::from_integer(ExactInteger::from(i64::from(value)))
}

fn expression(terms: Vec<(u32, ExactRational)>, value: i32) -> Expression {
    Expression {
        terms,
        constant: q(value),
    }
}

fn proxy_fixture() -> (Parsed, Originals, Originals, Lowered, Problem) {
    let text = script("(assert (= (ite b 1 2) 1))");
    let parsed = read(&text);
    let original = originals(&text);
    let rewritten = originals(&script("(assert b)"));
    let mut lowered = Lowered::new();
    lowered.input.boolean_variables = 1;
    lowered.boolean_symbols.insert(0, 0);
    lowered.original_roots.push(0);
    lowered.sources.push(RowSource::Root(0));
    let atoms = [
        (Relation::Equal, 1),
        (Relation::GreaterEqual, 0),
        (Relation::LessEqual, 1),
    ]
    .into_iter()
    .map(|(relation, value)| InputAtom {
        left: expression(vec![(0, q(1))], 0),
        relation,
        right: expression(vec![], value),
    })
    .collect();
    let problem = Problem {
        identity: "typed-binding-test".into(),
        group: "typed-binding-test".into(),
        variables: 1,
        atoms,
        nodes: vec![Node::Atom(0), Node::Atom(1), Node::Atom(2)],
        assertions: vec![0, 1, 2],
        expected: SolveResult::Unknown,
    };
    (parsed, original, rewritten, lowered, problem)
}

#[test]
fn rewritten_view_binds_and_rejects_changed_backend_roots_and_definitions() {
    let (parsed, original, rewritten, lowered, mut problem) = proxy_fixture();
    assert_eq!(
        bind_search_view(
            &parsed,
            &original,
            &rewritten,
            &lowered,
            &problem,
            &control()
        ),
        Ok(())
    );
    problem.nodes.push(Node::Not(0));
    problem.assertions[0] = 3;
    assert_eq!(
        bind_search_view(
            &parsed,
            &original,
            &rewritten,
            &lowered,
            &problem,
            &control()
        ),
        Err(Unbound::Assertion(0))
    );
    problem.assertions[0] = 0;
    problem.atoms[1].right.constant = q(1);
    assert_eq!(
        bind_search_view(
            &parsed,
            &original,
            &rewritten,
            &lowered,
            &problem,
            &control()
        ),
        Err(Unbound::Definitions)
    );
    problem.atoms[1].right.constant = q(0);
    problem.assertions.pop();
    assert_eq!(
        bind_search_view(
            &parsed,
            &original,
            &rewritten,
            &lowered,
            &problem,
            &control()
        ),
        Err(Unbound::Definitions)
    );
}

#[test]
fn source_anchor_and_current_root_positions_are_checked() {
    let (parsed, mut original, mut rewritten, lowered, problem) = proxy_fixture();
    original.roots[0].position = 1;
    assert!(bind_search_view(
        &parsed,
        &original,
        &rewritten,
        &lowered,
        &problem,
        &control()
    )
    .is_err());
    original.roots[0].position = 0;
    let numeral = original
        .nodes
        .iter()
        .position(|n| n.kind == K::IntNumeral)
        .unwrap();
    original.nodes[numeral].constant = Some(RealRational::from_parts(3.into(), 1.into()));
    assert_eq!(
        bind_search_view(
            &parsed,
            &original,
            &rewritten,
            &lowered,
            &problem,
            &control()
        ),
        Err(Unbound::Assertion(0))
    );
    let (_, original, _, _, _) = proxy_fixture();
    rewritten.roots[0].position = 1;
    assert!(bind_search_view(
        &parsed,
        &original,
        &rewritten,
        &lowered,
        &problem,
        &control()
    )
    .is_err());
    rewritten.roots.clear();
    assert!(matches!(
        bind_search_view(
            &parsed,
            &original,
            &rewritten,
            &lowered,
            &problem,
            &control()
        ),
        Err(Unbound::Count { .. })
    ));
}

#[test]
fn literal_roots_bind_without_variables_and_obey_stop() {
    for value in [false, true] {
        let body = if value {
            "(assert true)"
        } else {
            "(assert false)"
        };
        let text = script(body);
        let parsed = read(&text);
        let original = originals(&text);
        let mut rewritten = Originals::new();
        rewritten.nodes.push(RealNode {
            kind: K::BoolLiteral(value),
            sort: RealSort::Boolean,
            args: Box::new([]),
            constant: None,
        });
        rewritten.roots.push(RealRoot {
            node: 0,
            position: 0,
        });
        let mut lowered = Lowered::new();
        lowered.original_roots.push(0);
        lowered.sources.push(RowSource::Root(0));
        let problem = Problem {
            identity: "typed-literal-test".into(),
            group: "typed-literal-test".into(),
            variables: 0,
            atoms: vec![InputAtom {
                left: expression(vec![], 0),
                relation: Relation::Equal,
                right: expression(vec![], if value { 0 } else { 1 }),
            }],
            nodes: vec![Node::Atom(0)],
            assertions: vec![0],
            expected: SolveResult::Unknown,
        };
        assert_eq!(
            bind_search_view(
                &parsed,
                &original,
                &rewritten,
                &lowered,
                &problem,
                &control()
            ),
            Ok(())
        );
        let token = CancellationToken::new();
        token.cancel();
        let stopped = CheckControl::new(&CheckLimits {
            cancellation: Some(token),
            ..CheckLimits::default()
        });
        assert_eq!(
            bind_search_view(&parsed, &original, &rewritten, &lowered, &problem, &stopped),
            Err(Unbound::Stopped)
        );
    }
}

fn shape_matches_source_reader(body: &str, kind: K, arity: usize) {
    let text = script(body);
    let originals = originals(&text);
    typed_shape_matches_source_reader(&text, kind, arity, &originals);
}

fn typed_shape_matches_source_reader(text: &str, kind: K, arity: usize, originals: &Originals) {
    let parsed = read(text);
    assert!(originals
        .nodes
        .iter()
        .any(|node| node.kind == kind && node.args.len() == arity));
    let mut store = Store::default();
    let actual = roots(&parsed, originals, &mut store, &control()).unwrap();
    assert_eq!(actual.len(), parsed.forms.len());
    let mut reader = ReadSide::new(&parsed);
    for (form, root) in parsed.forms.iter().zip(actual) {
        assert_eq!(
            reader.read(&mut store, &control(), form).unwrap(),
            Value::Form(root)
        );
    }
}

#[test]
fn boolean_ite_import_matches_the_independent_source_reader() {
    shape_matches_source_reader("(assert (ite b c (not c)))", K::Itte, 3);
}

#[test]
fn singleton_conjunction_import_matches_the_independent_source_reader() {
    let text = script("(assert b)");
    let mut terms = originals(&text);
    let operand = terms.roots[0].node;
    terms.roots[0].node = u32::try_from(terms.nodes.len()).unwrap();
    terms.nodes.push(RealNode {
        kind: K::And,
        sort: RealSort::Boolean,
        args: vec![operand].into(),
        constant: None,
    });
    typed_shape_matches_source_reader(&text, K::And, 1, &terms);
}

#[test]
fn singleton_disjunction_import_matches_the_independent_source_reader() {
    let text = script("(assert b)");
    let mut terms = originals(&text);
    let operand = terms.roots[0].node;
    terms.roots[0].node = u32::try_from(terms.nodes.len()).unwrap();
    terms.nodes.push(RealNode {
        kind: K::Or,
        sort: RealSort::Boolean,
        args: vec![operand].into(),
        constant: None,
    });
    typed_shape_matches_source_reader(&text, K::Or, 1, &terms);
}

#[test]
fn nary_conjunction_import_matches_the_independent_source_reader() {
    shape_matches_source_reader("(assert (and b c (not b)))", K::And, 3);
}

#[test]
fn nary_disjunction_import_matches_the_independent_source_reader() {
    shape_matches_source_reader("(assert (or b c (not b)))", K::Or, 3);
}

#[test]
fn unary_add_import_matches_the_independent_source_reader() {
    let text = script("(assert (= x y))");
    let mut terms = originals(&text);
    let mut equality = terms.nodes[terms.roots[0].node as usize].clone();
    let operand = equality.args[0];
    equality.args[0] = u32::try_from(terms.nodes.len()).unwrap();
    terms.nodes.push(RealNode {
        kind: K::Add,
        sort: RealSort::Int,
        args: vec![operand].into(),
        constant: None,
    });
    terms.roots[0].node = u32::try_from(terms.nodes.len()).unwrap();
    terms.nodes.push(equality);
    typed_shape_matches_source_reader(&text, K::Add, 1, &terms);
}
