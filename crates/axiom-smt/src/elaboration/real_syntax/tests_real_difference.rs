use super::*;

fn difference_environment(logic: RealSyntaxLogic) -> RealSyntaxEnvironment {
    let mut env = environment(logic);
    env.add_symbol(Arc::from("z"), vec![], RealSyntaxSort::Real);
    env.add_symbol(Arc::from("b"), vec![], RealSyntaxSort::Boolean);
    env.add_definition(
        Arc::from("d"),
        vec![
            (Arc::from("p"), RealSyntaxSort::Real),
            (Arc::from("q"), RealSyntaxSort::Real),
        ],
        RealSyntaxSort::Real,
        form("(- p q)"),
    );
    env
}
const OUTSIDE_DIFFERENCE: [(&str, &str); 8] = [
    ("(<= (+ x y) 3)", "Leq"),
    ("(< (- x y z) 0)", "Lt"),
    ("(= (- (+ x x) y) 0)", "Equal"),
    ("(distinct x (+ y z))", "Distinct"),
    ("(<= (d x (+ y z)) 3)", "Leq"),
    ("(<= (* 2 x) y)", "Mul"),
    ("(<= (ite b (* 2 x) y) 5)", "Mul"),
    ("(<= (- x (* 1 y)) 0)", "Mul"),
];
const DIFFERENCE_FORMS: [&str; 12] = [
    "(<= (- x y) 3)",
    "(>= 3 (- x y))",
    "(<= x (+ y (/ 1 3)))",
    "(< x 2.5)",
    "(<= (- (+ x x) (+ y y)) 1)",
    "(= (- x y) (- 2))",
    "(distinct x y z)",
    "(<= (- (ite b x y) z) 0)",
    "(and b (> (- y x) (- (/ 7 2))))",
    "(<= (d x y) (- 5 (/ 1 2)))",
    "(= x y)",
    "(<= (/ (- x y) 2) 1)",
];

#[test]
fn real_difference_logic_refuses_relations_outside_the_difference_form() {
    let env = difference_environment(RealSyntaxLogic::QfRdl);
    for (text, form) in OUTSIDE_DIFFERENCE {
        assert_eq!(
            failure(&env, text),
            RealSyntaxErrorKind::NotDifferenceLogic {
                form: Arc::from(form)
            },
            "{text}"
        );
    }
}
#[test]
fn real_difference_logic_reads_difference_forms_and_linear_logics_read_both() {
    let rdl = difference_environment(RealSyntaxLogic::QfRdl);
    for text in DIFFERENCE_FORMS {
        graph(&rdl, text);
    }
    let lra = difference_environment(RealSyntaxLogic::QfLra);
    for text in DIFFERENCE_FORMS
        .into_iter()
        .chain(OUTSIDE_DIFFERENCE.map(|(text, _)| text))
    {
        graph(&lra, text);
    }
}
#[test]
fn a_divisor_with_variables_is_never_scaled_by_its_constant_part() {
    let symbol = |id| PreparedRealSyntaxNode::Application {
        operator: RealSyntaxOperator::Symbol(id),
        children: vec![],
        sort: RealSyntaxSort::Real,
        constant: None,
    };
    let literal = |value| PreparedRealSyntaxNode::Literal {
        value: integer(value),
        spelling: Arc::from(value.to_string()),
    };
    let apply = |operator, children, sort| PreparedRealSyntaxNode::Application {
        operator,
        children,
        sort,
        constant: None,
    };
    let nodes = vec![
        symbol(0),
        symbol(1),
        literal(2),
        apply(RealSyntaxOperator::Add, vec![1, 2], RealSyntaxSort::Real),
        apply(RealSyntaxOperator::Div, vec![0, 3], RealSyntaxSort::Real),
        literal(0),
        apply(RealSyntaxOperator::Leq, vec![4, 5], RealSyntaxSort::Boolean),
    ];
    let at = form("(<= (/ x (+ y 2)) 0)");
    let syntax = Syntax::from_tree(&at);
    let outcome = super::super::difference::validate(
        &nodes,
        6,
        &DefinitionSet::default(),
        &mut Default::default(),
        RealSyntaxLogic::QfRdl,
        &CheckControl::new(&CheckLimits::default()),
        syntax.root(),
    );
    assert!(matches!(
        outcome,
        Err(RealSyntaxOutcome::Error(PreparedRealSyntaxError {
            kind: RealSyntaxErrorKind::NotDifferenceLogic { .. },
            ..
        }))
    ));
}
