use super::*;
use crate::query::CheckLimits;

pub fn q(value: &str) -> ExactRational {
    ExactRational::parse(value).unwrap()
}

pub fn r(value: &str) -> RealRational {
    RealRational::parse(value).unwrap()
}

pub fn node(kind: RealNodeKind, sort: RealSort, args: &[u32]) -> RealNode {
    RealNode {
        kind,
        sort,
        args: args.into(),
        constant: None,
    }
}

pub fn numeral(value: &str) -> RealNode {
    RealNode {
        kind: RealNodeKind::RealNumeral,
        sort: RealSort::Real,
        args: Box::new([]),
        constant: Some(r(value)),
    }
}

pub fn roots(node: u32) -> RealRoots {
    RealRoots {
        assertions: vec![super::super::real_eval::RealRoot { node, position: 0 }]
            .into_boxed_slice(),
        assumptions: Box::new([]),
    }
}

pub fn lit(variable: u32, positive: bool) -> SatLiteral {
    SatLiteral { variable, positive }
}

pub fn clause(values: &[SatLiteral]) -> Clause {
    values
        .iter()
        .map(|literal| Literal {
            atom: AtomRef::SatVariable(literal.variable),
            positive: literal.positive,
        })
        .collect()
}

pub fn conflict_context(budget: usize) -> RealArithmeticContext {
    let nodes = vec![
        node(RealNodeKind::Variable(0), RealSort::Real, &[]),
        numeral("0"),
        numeral("1"),
        node(RealNodeKind::LessEqual, RealSort::Boolean, &[0, 1]),
        node(RealNodeKind::GreaterEqual, RealSort::Boolean, &[0, 2]),
        node(RealNodeKind::And, RealSort::Boolean, &[3, 4]),
        node(RealNodeKind::Equal, RealSort::Boolean, &[0, 1]),
        node(RealNodeKind::GreaterThan, RealSort::Boolean, &[0, 1]),
    ];
    let mut context = RealArithmeticContext::new_with_sources(
        nodes,
        roots(5),
        vec![0],
        vec![6, 7],
        Rc::new(CheckControl::new(&CheckLimits::default())),
        budget,
    )
    .unwrap();
    context
        .bind_atom(RealSource::Original(3), lit(1, true))
        .unwrap();
    context
        .bind_atom(RealSource::Original(4), lit(2, true))
        .unwrap();
    context
}

pub fn bound(tag: u32, source: u32, literal: SatLiteral, side: LraSide, value: &str) -> RealBound {
    RealBound {
        tag,
        source: RealSource::Original(source),
        literal,
        variable: Some(0),
        terms: vec![(0, q("1"))].into_boxed_slice(),
        side,
        value: q(value),
        strict: false,
    }
}

pub fn recipes() -> [RealBoundRecipe; 2] {
    [
        RealBoundRecipe {
            source: RealSource::Original(3),
            literal: lit(1, true),
            row: Some(0),
            bounds: vec![bound(11, 3, lit(1, true), LraSide::Upper, "0")].into_boxed_slice(),
        },
        RealBoundRecipe {
            source: RealSource::Original(4),
            literal: lit(2, true),
            row: Some(0),
            bounds: vec![bound(12, 4, lit(2, true), LraSide::Lower, "1")].into_boxed_slice(),
        },
    ]
}

fn prepared_conflict(budget: usize) -> (RealArithmeticContext, RealArithmeticEvidence, Clause) {
    let mut context = conflict_context(budget);
    let recipes = recipes();
    for recipe in &recipes {
        context.check_bound_recipe(recipe).unwrap();
    }
    let clause = clause(&[lit(1, false), lit(2, false)]);
    let evidence = RealArithmeticEvidence::Conflict {
        clause: clause.clone(),
        rows: Box::new([]),
        bounds: recipes
            .into_iter()
            .flat_map(|recipe| recipe.bounds.into_vec())
            .collect(),
        premises: vec![
            RealPremise {
                tag: 11,
                multiplier: q("1"),
            },
            RealPremise {
                tag: 12,
                multiplier: q("1"),
            },
        ]
        .into_boxed_slice(),
    };
    (context, evidence, clause)
}

#[test]
fn authentic_conflict_uses_certifier_farkas() {
    let (context, evidence, clause) = prepared_conflict(usize::MAX);
    assert_eq!(context.check(&evidence, &clause), Ok(()));
}

#[test]
fn changed_farkas_multiplier_is_refused() {
    let (context, mut evidence, clause) = prepared_conflict(usize::MAX);
    let RealArithmeticEvidence::Conflict { premises, .. } = &mut evidence else {
        unreachable!()
    };
    premises[0].multiplier = q("2");
    assert!(matches!(
        context.check(&evidence, &clause),
        Err(RealArithmeticRefusal::Farkas(
            LraFarkasRefusal::ResidualCoefficient { .. }
        ))
    ));
}

#[test]
fn zero_farkas_multiplier_is_refused() {
    let (context, mut evidence, clause) = prepared_conflict(usize::MAX);
    let RealArithmeticEvidence::Conflict { premises, .. } = &mut evidence else {
        unreachable!()
    };
    premises[0].multiplier = q("0");
    assert_eq!(
        context.check(&evidence, &clause),
        Err(RealArithmeticRefusal::Farkas(
            LraFarkasRefusal::NonPositiveMultiplier { tag: 11 }
        ))
    );
}

#[test]
fn conflict_clause_signs_are_authenticated() {
    let (context, mut evidence, mut clause) = prepared_conflict(usize::MAX);
    clause[0].positive = true;
    let RealArithmeticEvidence::Conflict {
        clause: carried, ..
    } = &mut evidence
    else {
        unreachable!()
    };
    *carried = clause.clone();
    assert_eq!(
        context.check(&evidence, &clause),
        Err(RealArithmeticRefusal::ClauseMismatch)
    );
}

#[test]
fn conflict_clause_order_is_bound() {
    let (context, evidence, mut clause) = prepared_conflict(usize::MAX);
    clause.reverse();
    assert_eq!(
        context.check(&evidence, &clause),
        Err(RealArithmeticRefusal::ClauseMismatch)
    );
}

#[test]
fn conflict_clause_multiplicity_is_bound() {
    let (context, mut evidence, clause) = prepared_conflict(usize::MAX);
    let mut duplicated = clause.into_vec();
    duplicated.push(duplicated[0]);
    let duplicated = duplicated.into_boxed_slice();
    let RealArithmeticEvidence::Conflict {
        clause: carried, ..
    } = &mut evidence
    else {
        unreachable!()
    };
    *carried = duplicated.clone();
    assert_eq!(
        context.check(&evidence, &duplicated),
        Err(RealArithmeticRefusal::ClauseMultiplicity)
    );
}

#[test]
fn bound_recipe_rejects_changed_value() {
    let mut context = conflict_context(usize::MAX);
    let mut recipe = recipes()[0].clone();
    recipe.bounds[0].value = q("1");
    assert_eq!(
        context.check_bound_recipe(&recipe),
        Err(RealArithmeticRefusal::BoundRecipeMismatch)
    );
}

#[test]
fn bound_recipe_rejects_source_polarity_change() {
    let mut context = conflict_context(usize::MAX);
    let mut recipe = recipes()[0].clone();
    recipe.literal.positive = false;
    recipe.bounds[0].literal = recipe.literal;
    assert_eq!(
        context.check_bound_recipe(&recipe),
        Err(RealArithmeticRefusal::BoundRecipeMismatch)
    );
}

#[test]
fn equality_recipe_rejects_dropped_bound() {
    let mut context = conflict_context(usize::MAX);
    context
        .bind_atom(RealSource::Original(6), lit(3, true))
        .unwrap();
    let recipe = RealBoundRecipe {
        source: RealSource::Original(6),
        literal: lit(3, true),
        row: Some(0),
        bounds: vec![
            bound(13, 6, lit(3, true), LraSide::Lower, "0"),
            bound(14, 6, lit(3, true), LraSide::Upper, "0"),
        ]
        .into_boxed_slice(),
    };
    context.check_bound_recipe(&recipe).unwrap();
    let dropped = RealBoundRecipe {
        bounds: vec![recipe.bounds[0].clone()].into_boxed_slice(),
        ..recipe
    };
    assert_eq!(
        context.check_bound_recipe(&dropped),
        Err(RealArithmeticRefusal::BoundRecipeMismatch)
    );
}

#[test]
fn changed_bound_after_recipe_is_refused() {
    let (context, mut evidence, clause) = prepared_conflict(usize::MAX);
    let RealArithmeticEvidence::Conflict { bounds, .. } = &mut evidence else {
        unreachable!()
    };
    bounds[0].strict = true;
    assert_eq!(
        context.check(&evidence, &clause),
        Err(RealArithmeticRefusal::BoundChanged(11))
    );
}

#[test]
fn conflict_requires_checked_bound_recipe() {
    let (_, evidence, clause) = prepared_conflict(usize::MAX);
    let context = conflict_context(usize::MAX);
    assert_eq!(
        context.check(&evidence, &clause),
        Err(RealArithmeticRefusal::UnknownCheckedBound(11))
    );
}

#[test]
fn conflict_requires_every_bound_premise() {
    let (context, mut evidence, clause) = prepared_conflict(usize::MAX);
    let RealArithmeticEvidence::Conflict { bounds, .. } = &mut evidence else {
        unreachable!()
    };
    *bounds = vec![bounds[0].clone()].into_boxed_slice();
    assert_eq!(
        context.check(&evidence, &clause),
        Err(RealArithmeticRefusal::UnknownCheckedBound(12))
    );
}

#[test]
fn changed_row_is_refused() {
    let nodes = vec![
        node(RealNodeKind::Variable(0), RealSort::Real, &[]),
        node(RealNodeKind::Variable(1), RealSort::Real, &[]),
        numeral("0"),
        numeral("1"),
        node(RealNodeKind::Add, RealSort::Real, &[0, 1]),
        node(RealNodeKind::LessEqual, RealSort::Boolean, &[4, 2]),
        node(RealNodeKind::GreaterEqual, RealSort::Boolean, &[4, 3]),
        node(RealNodeKind::And, RealSort::Boolean, &[5, 6]),
    ];
    let mut context = RealArithmeticContext::new(
        nodes,
        roots(7),
        vec![0, 1],
        Rc::new(CheckControl::new(&CheckLimits::default())),
        usize::MAX,
    )
    .unwrap();
    let mut bounds = Vec::new();
    for (source, literal, side, value, tag) in [
        (5, lit(1, true), LraSide::Upper, "0", 1),
        (6, lit(2, true), LraSide::Lower, "1", 2),
    ] {
        context
            .bind_atom(RealSource::Original(source), literal)
            .unwrap();
        let bound = RealBound {
            tag,
            source: RealSource::Original(source),
            literal,
            variable: Some(2),
            terms: vec![(0, q("1")), (1, q("1"))].into_boxed_slice(),
            side,
            value: q(value),
            strict: false,
        };
        context
            .check_bound_recipe(&RealBoundRecipe {
                source: bound.source,
                literal,
                row: Some(2),
                bounds: vec![bound.clone()].into_boxed_slice(),
            })
            .unwrap();
        bounds.push(bound);
    }
    let clause = clause(&[lit(1, false), lit(2, false)]);
    let mut evidence = RealArithmeticEvidence::Conflict {
        clause: clause.clone(),
        bounds: bounds.into_boxed_slice(),
        rows: vec![RealRow {
            slack: 2,
            terms: vec![(0, q("1")), (1, q("1"))].into_boxed_slice(),
        }]
        .into_boxed_slice(),
        premises: vec![
            RealPremise {
                tag: 1,
                multiplier: q("1"),
            },
            RealPremise {
                tag: 2,
                multiplier: q("1"),
            },
        ]
        .into_boxed_slice(),
    };
    assert_eq!(context.check(&evidence, &clause), Ok(()));
    let RealArithmeticEvidence::Conflict { rows, .. } = &mut evidence else {
        unreachable!()
    };
    rows[0].terms[1].1 = q("2");
    assert_eq!(
        context.check(&evidence, &clause),
        Err(RealArithmeticRefusal::RowMismatch)
    );
}

fn split_context() -> (RealArithmeticContext, RealArithmeticEvidence, Clause) {
    let mut context = conflict_context(usize::MAX);
    let sources = [
        RealSource::Split {
            origin: 6,
            relation: RealRelation::Less,
        },
        RealSource::Split {
            origin: 6,
            relation: RealRelation::Greater,
        },
        RealSource::Original(6),
    ];
    let literals = [lit(3, true), lit(4, true), lit(5, true)];
    for (&source, &literal) in sources.iter().zip(&literals) {
        context.bind_atom(source, literal).unwrap();
    }
    let clause = clause(&literals);
    let evidence = RealArithmeticEvidence::Split {
        clause: clause.clone(),
        sources: sources.into(),
        literals: literals.into(),
    };
    (context, evidence, clause)
}

#[test]
fn split_is_checked_against_original_equality() {
    let (context, evidence, clause) = split_context();
    assert_eq!(context.check(&evidence, &clause), Ok(()));
}

#[test]
fn split_wrong_branch_is_refused() {
    let (context, mut evidence, clause) = split_context();
    let RealArithmeticEvidence::Split { literals, .. } = &mut evidence else {
        unreachable!()
    };
    literals[0].positive = false;
    assert_eq!(
        context.check(&evidence, &clause),
        Err(RealArithmeticRefusal::SplitMismatch)
    );
}

#[test]
fn alias_original_atom_bindings_preserve_polarity() {
    let mut context = conflict_context(usize::MAX);
    context
        .bind_atom(RealSource::Original(7), lit(1, false))
        .unwrap();
    let recipe = RealBoundRecipe {
        source: RealSource::Original(7),
        literal: lit(1, false),
        row: Some(0),
        bounds: vec![RealBound {
            tag: 15,
            source: RealSource::Original(7),
            literal: lit(1, false),
            variable: Some(0),
            terms: vec![(0, q("1"))].into_boxed_slice(),
            side: LraSide::Lower,
            value: q("0"),
            strict: true,
        }]
        .into_boxed_slice(),
    };
    assert_eq!(context.check_bound_recipe(&recipe), Ok(()));
    assert_eq!(
        context.bind_atom(RealSource::Original(7), lit(1, true)),
        Err(RealArithmeticRefusal::BindingConflict(1))
    );
}

#[test]
fn negative_divisor_source_is_authenticated() {
    let nodes = vec![
        node(RealNodeKind::Variable(0), RealSort::Real, &[]),
        numeral("1"),
        node(RealNodeKind::UnaryMinus, RealSort::Real, &[0]),
        node(RealNodeKind::LessThan, RealSort::Boolean, &[2, 1]),
    ];
    let mut context = RealArithmeticContext::new(
        nodes,
        roots(3),
        vec![0],
        Rc::new(CheckControl::new(&CheckLimits::default())),
        usize::MAX,
    )
    .unwrap();
    context
        .bind_atom(RealSource::Original(3), lit(1, false))
        .unwrap();
    let recipe = RealBoundRecipe {
        source: RealSource::Original(3),
        literal: lit(1, false),
        row: Some(0),
        bounds: vec![RealBound {
            tag: 1,
            source: RealSource::Original(3),
            literal: lit(1, false),
            variable: Some(0),
            terms: vec![(0, q("1"))].into_boxed_slice(),
            side: LraSide::Lower,
            value: q("-1"),
            strict: true,
        }]
        .into_boxed_slice(),
    };
    assert_eq!(context.check_bound_recipe(&recipe), Ok(()));
}

#[test]
fn constant_false_disequality_has_checked_zero_row() {
    let nodes = vec![
        numeral("0"),
        node(RealNodeKind::Distinct, RealSort::Boolean, &[0, 0]),
    ];
    let mut context = RealArithmeticContext::new(
        nodes,
        roots(1),
        Vec::new(),
        Rc::new(CheckControl::new(&CheckLimits::default())),
        usize::MAX,
    )
    .unwrap();
    context
        .bind_atom(RealSource::Original(1), lit(1, true))
        .unwrap();
    let bound = RealBound {
        tag: 1,
        source: RealSource::Original(1),
        literal: lit(1, true),
        variable: None,
        terms: Box::new([]),
        side: LraSide::Upper,
        value: q("0"),
        strict: true,
    };
    context
        .check_bound_recipe(&RealBoundRecipe {
            source: bound.source,
            literal: bound.literal,
            row: None,
            bounds: vec![bound.clone()].into_boxed_slice(),
        })
        .unwrap();
    let clause = clause(&[lit(1, false)]);
    let evidence = RealArithmeticEvidence::Conflict {
        clause: clause.clone(),
        rows: Box::new([]),
        bounds: vec![bound].into_boxed_slice(),
        premises: vec![RealPremise {
            tag: 1,
            multiplier: q("1"),
        }]
        .into_boxed_slice(),
    };
    assert_eq!(context.check(&evidence, &clause), Ok(()));
}

#[test]
fn arithmetic_budget_exhaustion_is_incomplete() {
    let (context, evidence, clause) = prepared_conflict(1);
    assert_eq!(
        context.check(&evidence, &clause),
        Err(RealArithmeticRefusal::Incomplete)
    );
}

#[test]
fn original_source_not_in_registered_census_is_refused() {
    let mut context = conflict_context(usize::MAX);
    context.reachable.remove(&7);
    assert_eq!(
        context.bind_atom(RealSource::Original(7), lit(3, false)),
        Err(RealArithmeticRefusal::SourceUnreachable(7))
    );
}

#[test]
fn source_variable_census_matches_solver_order() {
    let nodes = vec![
        node(RealNodeKind::Variable(10), RealSort::Real, &[]),
        numeral("0"),
        node(RealNodeKind::LessEqual, RealSort::Boolean, &[0, 1]),
    ];
    let mut context = RealArithmeticContext::new(
        nodes,
        roots(2),
        vec![11, 10],
        Rc::new(CheckControl::new(&CheckLimits::default())),
        usize::MAX,
    )
    .unwrap();
    context
        .bind_atom(RealSource::Original(2), lit(1, true))
        .unwrap();
    let recipe = RealBoundRecipe {
        source: RealSource::Original(2),
        literal: lit(1, true),
        row: Some(1),
        bounds: vec![RealBound {
            tag: 1,
            source: RealSource::Original(2),
            literal: lit(1, true),
            variable: Some(1),
            terms: vec![(1, q("1"))].into_boxed_slice(),
            side: LraSide::Upper,
            value: q("0"),
            strict: false,
        }]
        .into_boxed_slice(),
    };
    assert_eq!(context.check_bound_recipe(&recipe), Ok(()));
}

#[test]
fn stopped_conflict_check_never_accepts() {
    let (mut context, evidence, clause) = prepared_conflict(usize::MAX);
    let cancellation = crate::query::CancellationToken::new();
    context.control = Rc::new(CheckControl::new(&CheckLimits {
        cancellation: Some(cancellation.clone()),
        ..CheckLimits::default()
    }));
    cancellation.cancel();
    assert_eq!(
        context.check(&evidence, &clause),
        Err(RealArithmeticRefusal::Stopped(StopReason::Cancelled))
    );
}

#[test]
fn symmetric_original_equality_is_authenticated_as_an_alias() {
    let nodes = vec![
        node(RealNodeKind::Variable(0), RealSort::Real, &[]),
        numeral("0"),
        node(RealNodeKind::Equal, RealSort::Boolean, &[0, 1]),
        node(RealNodeKind::Equal, RealSort::Boolean, &[1, 0]),
    ];
    let mut context = RealArithmeticContext::new_with_sources(
        nodes,
        roots(3),
        vec![0],
        vec![2],
        Rc::new(CheckControl::new(&CheckLimits::default())),
        usize::MAX,
    )
    .unwrap();
    context
        .bind_atom(RealSource::Original(2), lit(1, true))
        .unwrap();
    context
        .bind_atom(RealSource::Original(3), lit(1, true))
        .unwrap();
    assert!(context
        .check_boolean_step(&RealBooleanStep::Assertion {
            position: 0,
            literal: lit(1, true),
            clause: vec![lit(1, true)].into_boxed_slice()
        })
        .is_ok());
    assert_eq!(
        context.bind_atom(RealSource::Original(3), lit(1, false)),
        Err(RealArithmeticRefusal::BindingConflict(1))
    );
}

/// `x <= 0` asserted; the lemma `x >= 1 or x = 0` beside it; `x = 1` reached by neither.
fn lemma_context() -> RealArithmeticContext {
    let nodes = vec![
        node(RealNodeKind::Variable(0), RealSort::Real, &[]),
        numeral("0"),
        numeral("1"),
        node(RealNodeKind::LessEqual, RealSort::Boolean, &[0, 1]),
        node(RealNodeKind::GreaterEqual, RealSort::Boolean, &[0, 2]),
        node(RealNodeKind::Equal, RealSort::Boolean, &[0, 1]),
        node(RealNodeKind::Or, RealSort::Boolean, &[4, 5]),
        node(RealNodeKind::Equal, RealSort::Boolean, &[0, 2]),
    ];
    RealArithmeticContext::new_with_lemmas(
        nodes,
        roots(3),
        vec![RealRoot {
            node: 6,
            position: 0,
        }]
        .into_boxed_slice(),
        vec![0],
        Vec::new(),
        Rc::new(CheckControl::new(&CheckLimits::default())),
        1_000_000,
    )
    .unwrap()
}

#[test]
fn lemma_nodes_do_not_gain_original_authority() {
    let mut context = lemma_context();
    assert_eq!(
        context.bind_atom(RealSource::Original(4), lit(1, true)),
        Err(RealArithmeticRefusal::SourceUnreachable(4))
    );
    assert_eq!(
        context.bind_atom(RealSource::Lemma(3), lit(2, true)),
        Err(RealArithmeticRefusal::SourceUnreachable(3))
    );
    assert_eq!(
        context.bind_atom(RealSource::Lemma(4), lit(1, true)),
        Ok(())
    );
    assert_eq!(
        context.bind_atom(RealSource::Original(3), lit(2, true)),
        Ok(())
    );
    assert!(context.original_reaches(3) && !context.original_reaches(4));
}

#[test]
fn lemma_split_requires_earned_origin() {
    let mut context = lemma_context();
    let split = |origin| RealSource::Split {
        origin,
        relation: RealRelation::Less,
    };
    assert_eq!(context.bind_atom(split(5), lit(1, true)), Ok(()));
    assert_eq!(
        context.bind_atom(split(7), lit(2, true)),
        Err(RealArithmeticRefusal::SourceUnreachable(7))
    );
}

#[test]
fn a_lemma_step_names_its_lemma_root_only() {
    let mut context = lemma_context();
    context
        .bind_atom(RealSource::Original(3), lit(1, true))
        .unwrap();
    context
        .bind_atom(RealSource::Lemma(4), lit(2, true))
        .unwrap();
    context
        .bind_atom(RealSource::Lemma(5), lit(3, true))
        .unwrap();
    let (output, a, b) = (lit(4, true), lit(2, true), lit(3, true));
    let neg = RealArithmeticContext::invert;
    let gate = RealBooleanStep::Gate {
        node: 6,
        output,
        arguments: vec![a, b].into_boxed_slice(),
        clauses: vec![
            vec![output, neg(a)].into_boxed_slice(),
            vec![output, neg(b)].into_boxed_slice(),
            vec![neg(output), a, b].into_boxed_slice(),
        ]
        .into_boxed_slice(),
    };
    context.check_boolean_step(&gate).unwrap();
    let unit = |literal: SatLiteral| vec![literal].into_boxed_slice();
    for refused in [
        RealBooleanStep::Lemma {
            position: 1,
            literal: output,
            clause: unit(output),
        },
        RealBooleanStep::Lemma {
            position: 0,
            literal: lit(1, true),
            clause: unit(lit(1, true)),
        },
        RealBooleanStep::Assertion {
            position: 0,
            literal: output,
            clause: unit(output),
        },
    ] {
        assert_eq!(
            context.check_boolean_step(&refused),
            Err(RealArithmeticRefusal::RootMismatch),
            "{refused:?}"
        );
    }
    let lemma = RealBooleanStep::Lemma {
        position: 0,
        literal: output,
        clause: unit(output),
    };
    assert!(context.check_boolean_step(&lemma).is_ok());
    let assertion = RealBooleanStep::Assertion {
        position: 0,
        literal: lit(1, true),
        clause: unit(lit(1, true)),
    };
    assert!(context.check_boolean_step(&assertion).is_ok());
}

#[test]
fn real_lemma_bound_requires_passing_step() {
    let mut context = lemma_context();
    let split = |relation| RealSource::Split {
        origin: 5,
        relation,
    };
    let relations = [
        RealRelation::Less,
        RealRelation::Greater,
        RealRelation::Equal,
    ];
    let literals = [lit(5, true), lit(6, true), lit(7, true)];
    for (relation, literal) in relations.into_iter().zip(literals) {
        context.bind_atom(split(relation), literal).unwrap();
    }
    let evidence = RealArithmeticEvidence::Split {
        clause: clause(&literals),
        sources: relations.map(split).into(),
        literals: literals.into(),
    };
    // The split of a lemma atom before the lemma's own step has passed.
    assert_eq!(
        context.check(&evidence, &clause(&literals)),
        Err(RealArithmeticRefusal::SourceUnreachable(5))
    );
    context
        .bind_atom(RealSource::Lemma(4), lit(2, true))
        .unwrap();
    context
        .bind_atom(RealSource::Lemma(5), lit(3, true))
        .unwrap();
    let (output, a, b) = (lit(4, true), lit(2, true), lit(3, true));
    let neg = RealArithmeticContext::invert;
    let gate = RealBooleanStep::Gate {
        node: 6,
        output,
        arguments: vec![a, b].into_boxed_slice(),
        clauses: vec![
            vec![output, neg(a)].into_boxed_slice(),
            vec![output, neg(b)].into_boxed_slice(),
            vec![neg(output), a, b].into_boxed_slice(),
        ]
        .into_boxed_slice(),
    };
    context.check_boolean_step(&gate).unwrap();
    let lemma = RealBooleanStep::Lemma {
        position: 0,
        literal: output,
        clause: vec![output].into_boxed_slice(),
    };
    context.check_boolean_step(&lemma).unwrap();
    assert_eq!(context.check(&evidence, &clause(&literals)), Ok(()));
}

fn cancelled_equality_context() -> RealArithmeticContext {
    let nodes = vec![
        node(RealNodeKind::Variable(0), RealSort::Real, &[]),
        numeral("1"),
        node(RealNodeKind::Add, RealSort::Real, &[0, 1]),
        node(RealNodeKind::Equal, RealSort::Boolean, &[0, 2]),
        node(RealNodeKind::Equal, RealSort::Boolean, &[2, 0]),
        node(RealNodeKind::Equal, RealSort::Boolean, &[0, 0]),
        node(RealNodeKind::And, RealSort::Boolean, &[3, 4, 5]),
    ];
    RealArithmeticContext::new(
        nodes,
        roots(6),
        vec![0],
        Rc::new(CheckControl::new(&CheckLimits::default())),
        usize::MAX,
    )
    .unwrap()
}

#[test]
fn cancelled_reversed_equalities_require_distinct_literals() {
    let mut context = cancelled_equality_context();
    context
        .bind_atom(RealSource::Original(3), lit(1, true))
        .unwrap();
    assert_eq!(
        context.bind_atom(RealSource::Original(4), lit(1, true)),
        Err(RealArithmeticRefusal::BindingConflict(1))
    );
    assert_eq!(
        context.bind_atom(RealSource::Original(4), lit(2, true)),
        Ok(())
    );
}

#[test]
fn cancelled_equality_cannot_alias_an_equality_of_another_truth() {
    let mut context = cancelled_equality_context();
    context
        .bind_atom(RealSource::Original(3), lit(1, true))
        .unwrap();
    assert_eq!(
        context.bind_atom(RealSource::Original(5), lit(1, true)),
        Err(RealArithmeticRefusal::BindingConflict(1))
    );
    assert_eq!(
        context.bind_atom(RealSource::Original(5), lit(2, true)),
        Ok(())
    );
}

#[test]
fn cancelled_equality_bindings_preserve_polarity() {
    for source in [3, 4] {
        let mut context = cancelled_equality_context();
        context
            .bind_atom(RealSource::Original(3), lit(1, true))
            .unwrap();
        assert_eq!(
            context.bind_atom(RealSource::Original(source), lit(1, false)),
            Err(RealArithmeticRefusal::BindingConflict(1))
        );
    }
}
