use super::tests::*;
use super::*;

use crate::certify::lra_farkas::LraSide;
use crate::query::CheckLimits;

// x, y real; c Boolean; d = (ite c x y) the first column past x and y.
const D: u32 = 3;
const FOLDED: u32 = 9;
const BOOLEAN_ITE: u32 = 11;
const NONLINEAR_BRANCH: u32 = 13;
const UNREACHABLE: u32 = 16;

fn definition_nodes() -> Vec<RealNode> {
    vec![
        node(RealNodeKind::Variable(0), RealSort::Real, &[]),
        node(RealNodeKind::Variable(1), RealSort::Real, &[]),
        node(RealNodeKind::Variable(2), RealSort::Boolean, &[]),
        node(RealNodeKind::Itte, RealSort::Real, &[2, 0, 1]),
        numeral("0"),
        node(RealNodeKind::LessThan, RealSort::Boolean, &[3, 4]),
        node(RealNodeKind::GreaterThan, RealSort::Boolean, &[0, 4]),
        node(RealNodeKind::LessThan, RealSort::Boolean, &[1, 4]),
        node(RealNodeKind::BoolLiteral(true), RealSort::Boolean, &[]),
        node(RealNodeKind::Itte, RealSort::Real, &[8, 0, 1]),
        node(RealNodeKind::GreaterEqual, RealSort::Boolean, &[9, 4]),
        node(RealNodeKind::Itte, RealSort::Boolean, &[2, 6, 7]),
        node(RealNodeKind::Mul, RealSort::Real, &[0, 1]),
        node(RealNodeKind::Itte, RealSort::Real, &[2, 12, 0]),
        node(RealNodeKind::LessEqual, RealSort::Boolean, &[13, 4]),
        node(RealNodeKind::And, RealSort::Boolean, &[5, 6, 7, 10, 11, 14]),
        node(RealNodeKind::Itte, RealSort::Real, &[2, 1, 0]),
    ]
}

fn definition_context() -> RealArithmeticContext {
    let mut context = RealArithmeticContext::new(
        definition_nodes(),
        roots(15),
        vec![0, 1],
        Rc::new(CheckControl::new(&CheckLimits::default())),
        usize::MAX,
    )
    .unwrap();
    context.bind_boolean_atom(2, lit(1, true)).unwrap();
    context
        .bind_atom(RealSource::Original(6), lit(4, true))
        .unwrap();
    context
}

fn definition(branch: bool, relation: RealRelation) -> RealSource {
    RealSource::Definition {
        ite: D,
        branch,
        relation,
    }
}

fn step(
    branch: bool,
    condition: SatLiteral,
    bound: SatLiteral,
    clause: &[SatLiteral],
) -> RealBooleanStep {
    RealBooleanStep::Definition {
        node: D,
        branch,
        relation: RealRelation::LessEqual,
        condition,
        bound,
        clause: clause.into(),
    }
}

/// `x - d >= 0`: the canonical row of `d <= x` over the columns x (0) and
/// d (2), as the recipe of the true branch's `<=` carries it.
fn true_branch_recipe(terms: &[(u32, &str)], row: u32) -> RealBoundRecipe {
    let source = definition(true, RealRelation::LessEqual);
    RealBoundRecipe {
        source,
        literal: lit(10, true),
        row: Some(row),
        bounds: vec![RealBound {
            tag: 30,
            source,
            literal: lit(10, true),
            variable: Some(row),
            terms: terms
                .iter()
                .map(|&(variable, value)| (variable, q(value)))
                .collect(),
            side: LraSide::Lower,
            value: q("0"),
            strict: false,
        }]
        .into_boxed_slice(),
    }
}

#[test]
fn ite_columns_follow_the_declared_symbols_in_node_order() {
    let context = definition_context();
    // Columns 2, 3 and 4 for the ites at 3, 13 and 16; the folded and the
    // Boolean ite take none.
    assert_eq!(context.problem_variables, 5);
    let column = |at: usize| context.forms[at].as_ref().map(|form| form.terms.clone());
    assert_eq!(column(3), Some(BTreeMap::from([(2, one())])));
    assert_eq!(column(13), Some(BTreeMap::from([(3, one())])));
    assert_eq!(column(16), Some(BTreeMap::from([(4, one())])));
    assert_eq!(column(FOLDED as usize), Some(BTreeMap::from([(0, one())])));
    assert!(column(BOOLEAN_ITE as usize).is_none());
}

#[test]
fn a_definition_row_reads_the_node_and_a_column_slack_is_refused() {
    let mut context = definition_context();
    context
        .bind_atom(definition(true, RealRelation::LessEqual), lit(10, true))
        .unwrap();
    let recipe = true_branch_recipe(&[(0, "1"), (2, "-1")], 5);
    assert_eq!(
        context
            .clone()
            .check_bound_recipe(&true_branch_recipe(&[(0, "1"), (2, "-1")], 2)),
        Err(RealArithmeticRefusal::RowMismatch)
    );
    // The false branch's shape (y - d >= 0) under the true branch's source.
    assert_eq!(
        context
            .clone()
            .check_bound_recipe(&true_branch_recipe(&[(1, "1"), (2, "-1")], 5)),
        Err(RealArithmeticRefusal::BoundRecipeMismatch)
    );
    assert!(context.check_bound_recipe(&recipe).is_ok());
}

#[test]
fn a_definition_of_anything_but_an_unfolded_reachable_real_ite_is_refused() {
    let mut context = definition_context();
    let at = |ite: u32, branch: bool, relation: RealRelation| RealSource::Definition {
        ite,
        branch,
        relation,
    };
    for (source, refusal) in [
        (
            at(FOLDED, true, RealRelation::LessEqual),
            RealArithmeticRefusal::UnsupportedSource(FOLDED),
        ),
        (
            at(BOOLEAN_ITE, true, RealRelation::LessEqual),
            RealArithmeticRefusal::UnsupportedSource(BOOLEAN_ITE),
        ),
        (
            at(5, true, RealRelation::LessEqual),
            RealArithmeticRefusal::UnsupportedSource(5),
        ),
        (
            at(UNREACHABLE, true, RealRelation::LessEqual),
            RealArithmeticRefusal::SourceUnreachable(UNREACHABLE),
        ),
        (
            at(NONLINEAR_BRANCH, true, RealRelation::LessEqual),
            RealArithmeticRefusal::UnsupportedSource(12),
        ),
        (
            at(D, true, RealRelation::Equal),
            RealArithmeticRefusal::UnsupportedSource(D),
        ),
        (
            at(D, true, RealRelation::Less),
            RealArithmeticRefusal::UnsupportedSource(D),
        ),
    ] {
        assert_eq!(
            context.bind_atom(source, lit(20, true)),
            Err(refusal),
            "{source:?}"
        );
    }
    assert!(context
        .bind_atom(
            at(NONLINEAR_BRANCH, false, RealRelation::LessEqual),
            lit(21, true)
        )
        .is_ok());
}

#[test]
fn a_definition_records_no_boolean_and_one_variable_holds_one_shape() {
    let mut context = definition_context();
    context
        .bind_atom(definition(true, RealRelation::LessEqual), lit(10, true))
        .unwrap();
    assert!(!context.boolean_bindings.contains_key(&10));
    assert_eq!(
        context.bind_atom(definition(false, RealRelation::LessEqual), lit(10, true)),
        Err(RealArithmeticRefusal::BindingConflict(10))
    );
}

#[test]
fn the_defining_clause_is_exactly_not_c_or_e_for_the_true_branch() {
    let c = lit(1, true);
    let not_c = lit(1, false);
    let e = lit(10, true);
    assert!(definition_context()
        .check_boolean_step(&step(true, c, e, &[not_c, e]))
        .is_ok());
    assert!(definition_context()
        .check_boolean_step(&step(false, c, e, &[c, e]))
        .is_ok());
    let mismatch = Err(RealArithmeticRefusal::BooleanStepMismatch);
    for (name, planted) in [
        ("swapped polarity", step(true, c, e, &[c, e])),
        (
            "sibling condition",
            step(true, lit(4, true), e, &[lit(4, false), e]),
        ),
        ("missing not c", step(true, c, e, &[e])),
        ("extra literal", step(true, c, e, &[not_c, e, lit(4, true)])),
        ("reordered", step(true, c, e, &[e, not_c])),
        ("bound is the condition", step(true, c, c, &[not_c, c])),
    ] {
        assert_eq!(
            definition_context().check_boolean_step(&planted),
            mismatch,
            "{name}"
        );
    }
    let mut context = definition_context();
    context
        .bind_atom(definition(false, RealRelation::LessEqual), e)
        .unwrap();
    assert_eq!(
        context.check_boolean_step(&step(true, c, e, &[not_c, e])),
        Err(RealArithmeticRefusal::BindingConflict(10)),
        "e bound to the other branch"
    );
    let distinct = RealBooleanStep::Definition {
        node: D,
        branch: true,
        relation: RealRelation::Distinct,
        condition: c,
        bound: e,
        clause: vec![not_c, e].into_boxed_slice(),
    };
    assert_eq!(
        definition_context().check_boolean_step(&distinct),
        Err(RealArithmeticRefusal::UnsupportedSource(D))
    );
}
