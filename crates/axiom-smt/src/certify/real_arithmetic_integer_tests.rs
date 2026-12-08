use super::*;
use crate::query::CheckLimits;

fn q(value: &str) -> ExactRational {
    ExactRational::parse(value).unwrap()
}
fn z(value: i64) -> ExactInteger {
    ExactInteger::from(value)
}
fn literal(variable: u32) -> SatLiteral {
    SatLiteral {
        variable,
        positive: true,
    }
}
fn clause(literals: &[SatLiteral]) -> Clause {
    literals
        .iter()
        .map(|literal| Literal {
            atom: AtomRef::SatVariable(literal.variable),
            positive: literal.positive,
        })
        .collect()
}
fn node(kind: RealNodeKind, sort: RealSort, args: &[u32]) -> RealNode {
    RealNode {
        kind,
        sort,
        args: args.into(),
        constant: None,
    }
}
fn numeral(value: &str) -> RealNode {
    RealNode {
        kind: RealNodeKind::RealNumeral,
        sort: RealSort::Real,
        args: Box::new([]),
        constant: Some(RealRational::parse(value).unwrap()),
    }
}
fn make_context(nodes: Vec<RealNode>, sources: Vec<u32>, variables: u32) -> RealArithmeticContext {
    let control = Rc::new(CheckControl::new(&CheckLimits::default()));
    let mut context = RealArithmeticContext::new_with_sources(
        nodes,
        RealRoots {
            assertions: Box::new([]),
            assumptions: Box::new([]),
        },
        (0..variables).collect(),
        sources,
        control,
        usize::MAX,
    )
    .unwrap();
    context
        .enable_integer_mode((0..variables).collect())
        .unwrap();
    context
}
fn original_record(
    source: u32,
    variable: u32,
    terms: &[(u32, &str)],
    value: &str,
    relation: RealRelation,
    scale: i64,
    gcd: i64,
) -> IntegerAtomRecord {
    IntegerAtomRecord {
        source: RealSource::Original(source),
        literal: literal(variable),
        rounding: Some(IntegerRounding {
            scale: z(scale),
            gcd: z(gcd),
        }),
        terms: terms
            .iter()
            .map(|(variable, coefficient)| (*variable, q(coefficient)))
            .collect(),
        value: q(value),
        relation,
    }
}
fn synthetic(
    source: u32,
    variable: u32,
    terms: &[(u32, &str)],
    value: &str,
    relation: RealRelation,
) -> IntegerAtomRecord {
    IntegerAtomRecord {
        source: RealSource::IntegerSynthetic(source),
        literal: literal(variable),
        rounding: None,
        terms: terms
            .iter()
            .map(|(variable, coefficient)| (*variable, q(coefficient)))
            .collect(),
        value: q(value),
        relation,
    }
}
fn rounded_fixture() -> (RealArithmeticContext, IntegerAtomRecord) {
    let nodes = vec![
        node(RealNodeKind::Variable(0), RealSort::Real, &[]),
        node(RealNodeKind::Variable(1), RealSort::Real, &[]),
        numeral("2"),
        numeral("4"),
        node(RealNodeKind::Mul, RealSort::Real, &[2, 0]),
        node(RealNodeKind::Mul, RealSort::Real, &[3, 1]),
        node(RealNodeKind::Add, RealSort::Real, &[4, 5]),
        numeral("5"),
        node(RealNodeKind::LessEqual, RealSort::Boolean, &[6, 7]),
    ];
    (
        make_context(nodes, vec![8], 2),
        original_record(
            8,
            3,
            &[(0, "1"), (1, "2")],
            "2",
            RealRelation::LessEqual,
            2,
            2,
        ),
    )
}
fn recipe(
    record: &IntegerAtomRecord,
    row: Option<u32>,
    tag: u32,
    side: LraSide,
) -> RealBoundRecipe {
    let canonical = table_canonical(&Canonical {
        terms: record.terms.clone(),
        value: record.value.clone(),
        relation: record.relation,
    });
    RealBoundRecipe {
        source: record.source,
        literal: record.literal,
        row,
        bounds: vec![RealBound {
            tag,
            source: record.source,
            literal: record.literal,
            variable: row,
            terms: canonical.terms,
            side,
            value: canonical.value,
            strict: false,
        }]
        .into_boxed_slice(),
    }
}
fn branch_fixture() -> (RealArithmeticContext, RealArithmeticEvidence, Clause) {
    let mut context = make_context(
        vec![
            node(RealNodeKind::Variable(0), RealSort::Real, &[]),
            numeral("0"),
            node(RealNodeKind::Equal, RealSort::Boolean, &[0, 1]),
            node(RealNodeKind::Variable(1), RealSort::Real, &[]),
        ],
        vec![2],
        2,
    );
    let upper = synthetic(0, 1, &[(0, "1")], "-4", RealRelation::LessEqual);
    let lower = synthetic(1, 2, &[(0, "1")], "-3", RealRelation::GreaterEqual);
    context.bind_integer_atom(&upper).unwrap();
    context.bind_integer_atom(&lower).unwrap();
    let literals = vec![upper.literal, lower.literal].into_boxed_slice();
    let clause = clause(&literals);
    let evidence = RealArithmeticEvidence::Split {
        clause: clause.clone(),
        sources: vec![upper.source, lower.source].into_boxed_slice(),
        literals,
    };
    (context, evidence, clause)
}
fn trichotomy_fixture() -> (RealArithmeticContext, RealArithmeticEvidence, Clause) {
    let mut context = make_context(
        vec![
            node(RealNodeKind::Variable(0), RealSort::Real, &[]),
            numeral("0"),
            node(RealNodeKind::Equal, RealSort::Boolean, &[0, 1]),
        ],
        vec![2],
        1,
    );
    let equal = original_record(2, 3, &[(0, "1")], "0", RealRelation::Equal, 1, 1);
    let upper = synthetic(0, 1, &[(0, "1")], "-1", RealRelation::LessEqual);
    let lower = synthetic(1, 2, &[(0, "1")], "1", RealRelation::GreaterEqual);
    for record in [&equal, &upper, &lower] {
        context.bind_integer_atom(record).unwrap();
    }
    let literals = vec![upper.literal, lower.literal, equal.literal].into_boxed_slice();
    let clause = clause(&literals);
    let evidence = RealArithmeticEvidence::Split {
        clause: clause.clone(),
        sources: vec![upper.source, lower.source, equal.source].into_boxed_slice(),
        literals,
    };
    (context, evidence, clause)
}

#[test]
fn integer_rounded_bound_record_checks_original_gcd_and_recipe() {
    let (mut context, record) = rounded_fixture();
    context.bind_integer_atom(&record).unwrap();
    context.bind_atom(record.source, record.literal).unwrap();
    assert_eq!(
        context.check_bound_recipe(&recipe(&record, Some(2), 0, LraSide::Upper)),
        Ok(())
    );
}
#[test]
fn integer_complement_bounds_may_state_their_integer_rounding() {
    // `x + 2y <= 2` over integers: its complement is `x + 2y > 2`, which the integer form rounds to `x + 2y >= 3`.
    let checked = |value: &str, strict: bool| {
        let (mut context, record) = rounded_fixture();
        context.bind_integer_atom(&record).unwrap();
        context.bind_atom(record.source, record.literal).unwrap();
        let negative = SatLiteral {
            positive: false,
            ..record.literal
        };
        let mut complement = recipe(&record, Some(2), 1, LraSide::Lower);
        complement.literal = negative;
        complement.bounds = complement
            .bounds
            .iter()
            .map(|bound| RealBound {
                literal: negative,
                value: q(value),
                strict,
                ..bound.clone()
            })
            .collect();
        context.check_bound_recipe(&complement)
    };
    assert_eq!(checked("3", false), Ok(()));
    assert_eq!(checked("2", true), Ok(()));
    assert_eq!(
        checked("4", false),
        Err(RealArithmeticRefusal::BoundRecipeMismatch)
    );
    assert_eq!(
        checked("2", false),
        Err(RealArithmeticRefusal::BoundRecipeMismatch)
    );
}
#[test]
fn integer_rounded_bound_wrong_scale_is_refused() {
    let (mut context, mut record) = rounded_fixture();
    record.rounding.as_mut().unwrap().scale = z(1);
    assert_eq!(
        context.bind_integer_atom(&record),
        Err(RealArithmeticRefusal::IntegerRounding)
    );
}
#[test]
fn integer_rounded_bound_wrong_gcd_is_refused() {
    let (mut context, mut record) = rounded_fixture();
    record.rounding.as_mut().unwrap().gcd = z(1);
    assert_eq!(
        context.bind_integer_atom(&record),
        Err(RealArithmeticRefusal::IntegerRounding)
    );
}
#[test]
fn integer_rounded_bound_missing_rounding_is_refused() {
    let (mut context, mut record) = rounded_fixture();
    record.rounding = None;
    assert_eq!(
        context.bind_integer_atom(&record),
        Err(RealArithmeticRefusal::IntegerRounding)
    );
}
#[test]
fn integer_rounded_bound_wrong_terms_is_refused() {
    let (mut context, mut record) = rounded_fixture();
    record.terms[1].1 = q("3");
    assert_eq!(
        context.bind_integer_atom(&record),
        Err(RealArithmeticRefusal::IntegerAtomMismatch)
    );
}
#[test]
fn integer_rounded_bound_wrong_value_is_refused() {
    let (mut context, mut record) = rounded_fixture();
    record.value = q("3");
    assert_eq!(
        context.bind_integer_atom(&record),
        Err(RealArithmeticRefusal::IntegerAtomMismatch)
    );
}
#[test]
fn integer_rounded_bound_wrong_relation_is_refused() {
    let (mut context, mut record) = rounded_fixture();
    record.relation = RealRelation::GreaterEqual;
    assert_eq!(
        context.bind_integer_atom(&record),
        Err(RealArithmeticRefusal::IntegerAtomMismatch)
    );
}
#[test]
fn integer_rounded_bound_requires_integer_variables() {
    let (mut context, record) = rounded_fixture();
    context.integer_variables.remove(&1);
    assert_eq!(
        context.bind_integer_atom(&record),
        Err(RealArithmeticRefusal::IntegerVariable)
    );
}
#[test]
fn integer_negative_constant_and_leading_coefficient_round_exactly() {
    for (coefficient, rhs, relation, expected) in [
        ("1", "-3/2", RealRelation::LessEqual, "-2"),
        ("-2", "3", RealRelation::GreaterEqual, "-1"),
    ] {
        let nodes = vec![
            node(RealNodeKind::Variable(0), RealSort::Real, &[]),
            numeral(coefficient),
            node(RealNodeKind::Mul, RealSort::Real, &[1, 0]),
            numeral(rhs),
            node(RealNodeKind::LessEqual, RealSort::Boolean, &[2, 3]),
        ];
        let mut context = make_context(nodes, vec![4], 1);
        let record = original_record(4, 1, &[(0, "1")], expected, relation, 2, 2);
        assert_eq!(context.bind_integer_atom(&record), Ok(()));
    }
}
#[test]
fn integer_fractional_equality_constant_record_is_checked() {
    let nodes = vec![
        node(RealNodeKind::Variable(0), RealSort::Real, &[]),
        numeral("1/2"),
        node(RealNodeKind::Equal, RealSort::Boolean, &[0, 1]),
    ];
    let mut context = make_context(nodes, vec![2], 1);
    let record = original_record(2, 1, &[], "1", RealRelation::GreaterEqual, 2, 2);
    context.bind_integer_atom(&record).unwrap();
    assert_eq!(
        context.check_bound_recipe(&recipe(&record, None, 0, LraSide::Lower)),
        Ok(())
    );
}
#[test]
fn integer_branch_tautology_at_negative_value_is_checked() {
    let (context, evidence, clause) = branch_fixture();
    assert_eq!(context.check(&evidence, &clause), Ok(()));
}
fn replace_split_branch(
    context: &mut RealArithmeticContext,
    evidence: &mut RealArithmeticEvidence,
    slot: usize,
    record: &IntegerAtomRecord,
) -> Clause {
    context.bind_integer_atom(record).unwrap();
    let RealArithmeticEvidence::Split {
        clause: carried,
        sources,
        literals,
    } = evidence
    else {
        unreachable!()
    };
    sources[slot] = record.source;
    literals[slot] = record.literal;
    let actual = clause(literals);
    *carried = actual.clone();
    actual
}

#[test]
fn integer_branch_wrong_gap_is_refused() {
    let (mut context, mut evidence, _) = branch_fixture();
    let record = synthetic(7, 7, &[(0, "1")], "-2", RealRelation::GreaterEqual);
    let clause = replace_split_branch(&mut context, &mut evidence, 1, &record);
    assert_eq!(
        context.check(&evidence, &clause),
        Err(RealArithmeticRefusal::SplitMismatch)
    );
}
#[test]
fn integer_branch_wrong_relation_is_refused() {
    let (mut context, mut evidence, _) = branch_fixture();
    let record = synthetic(7, 7, &[(0, "1")], "-4", RealRelation::GreaterEqual);
    let clause = replace_split_branch(&mut context, &mut evidence, 0, &record);
    assert_eq!(
        context.check(&evidence, &clause),
        Err(RealArithmeticRefusal::SplitMismatch)
    );
}
#[test]
fn integer_branch_wrong_terms_is_refused() {
    let (mut context, mut evidence, _) = branch_fixture();
    let record = synthetic(7, 7, &[(1, "1")], "-3", RealRelation::GreaterEqual);
    let clause = replace_split_branch(&mut context, &mut evidence, 1, &record);
    assert_eq!(
        context.check(&evidence, &clause),
        Err(RealArithmeticRefusal::SplitMismatch)
    );
}
#[test]
fn integer_branch_wrong_clause_is_refused() {
    let (context, evidence, mut clause) = branch_fixture();
    clause[1].positive = false;
    assert_eq!(
        context.check(&evidence, &clause),
        Err(RealArithmeticRefusal::ClauseMismatch)
    );
}
#[test]
fn integer_trichotomy_tautology_is_checked() {
    let (context, evidence, clause) = trichotomy_fixture();
    assert_eq!(context.check(&evidence, &clause), Ok(()));
}
#[test]
fn integer_trichotomy_wrong_middle_value_is_refused() {
    let (mut context, mut evidence, _) = trichotomy_fixture();
    let record = synthetic(7, 7, &[(0, "1")], "1", RealRelation::Equal);
    let clause = replace_split_branch(&mut context, &mut evidence, 2, &record);
    assert_eq!(
        context.check(&evidence, &clause),
        Err(RealArithmeticRefusal::SplitMismatch)
    );
}
#[test]
fn integer_trichotomy_wrong_middle_relation_is_refused() {
    let (mut context, mut evidence, _) = trichotomy_fixture();
    let record = synthetic(7, 7, &[(0, "1")], "0", RealRelation::GreaterEqual);
    let clause = replace_split_branch(&mut context, &mut evidence, 2, &record);
    assert_eq!(
        context.check(&evidence, &clause),
        Err(RealArithmeticRefusal::SplitMismatch)
    );
}
#[test]
fn integer_synthetic_fractional_coefficient_is_refused() {
    let (mut context, _, _) = branch_fixture();
    let record = synthetic(4, 4, &[(0, "1/2")], "1", RealRelation::LessEqual);
    assert_eq!(
        context.bind_integer_atom(&record),
        Err(RealArithmeticRefusal::IntegerAtomMismatch)
    );
}
#[test]
fn integer_synthetic_fractional_cut_is_refused() {
    let (mut context, _, _) = branch_fixture();
    let record = synthetic(4, 4, &[(0, "1")], "1/2", RealRelation::LessEqual);
    assert_eq!(
        context.bind_integer_atom(&record),
        Err(RealArithmeticRefusal::IntegerAtomMismatch)
    );
}
#[test]
fn integer_synthetic_noninteger_variable_is_refused() {
    let (mut context, _, _) = branch_fixture();
    let record = synthetic(4, 4, &[(2, "1")], "1", RealRelation::LessEqual);
    assert_eq!(
        context.bind_integer_atom(&record),
        Err(RealArithmeticRefusal::IntegerVariable)
    );
}
#[test]
fn integer_synthetic_negative_leading_coefficient_is_refused() {
    let (mut context, _, _) = branch_fixture();
    let record = synthetic(4, 4, &[(0, "-1")], "1", RealRelation::LessEqual);
    assert_eq!(
        context.bind_integer_atom(&record),
        Err(RealArithmeticRefusal::IntegerAtomMismatch)
    );
}
#[test]
fn integer_synthetic_nonprimitive_terms_is_refused() {
    let (mut context, _, _) = branch_fixture();
    let record = synthetic(4, 4, &[(0, "2")], "1", RealRelation::LessEqual);
    assert_eq!(
        context.bind_integer_atom(&record),
        Err(RealArithmeticRefusal::IntegerAtomMismatch)
    );
}
#[test]
fn integer_synthetic_strict_relation_is_refused() {
    let (mut context, _, _) = branch_fixture();
    let record = synthetic(4, 4, &[(0, "1")], "1", RealRelation::Less);
    assert_eq!(
        context.bind_integer_atom(&record),
        Err(RealArithmeticRefusal::IntegerAtomMismatch)
    );
}
#[test]
fn integer_synthetic_rounding_payload_is_refused() {
    let (mut context, _, _) = branch_fixture();
    let mut record = synthetic(4, 4, &[(0, "1")], "1", RealRelation::LessEqual);
    record.rounding = Some(IntegerRounding {
        scale: z(1),
        gcd: z(1),
    });
    assert_eq!(
        context.bind_integer_atom(&record),
        Err(RealArithmeticRefusal::IntegerAtomMismatch)
    );
}
#[test]
fn integer_synthetic_cannot_be_bound_without_record() {
    let (mut context, _, _) = branch_fixture();
    assert_eq!(
        context.bind_atom(RealSource::IntegerSynthetic(9), literal(9)),
        Err(RealArithmeticRefusal::SourceBindingMismatch)
    );
}

fn leaf_fixture() -> (RealArithmeticContext, RealArithmeticEvidence, Clause) {
    let nodes = vec![
        node(RealNodeKind::Variable(0), RealSort::Real, &[]),
        numeral("1/2"),
        node(RealNodeKind::LessEqual, RealSort::Boolean, &[0, 1]),
        node(RealNodeKind::GreaterEqual, RealSort::Boolean, &[0, 1]),
    ];
    let mut context = make_context(nodes, vec![2, 3], 1);
    let upper = original_record(2, 1, &[(0, "1")], "0", RealRelation::LessEqual, 2, 2);
    let lower = original_record(3, 2, &[(0, "1")], "1", RealRelation::GreaterEqual, 2, 2);
    let mut bounds = Vec::new();
    for (tag, record, side) in [(0, &upper, LraSide::Upper), (1, &lower, LraSide::Lower)] {
        context.bind_integer_atom(record).unwrap();
        let recipe = recipe(record, Some(0), tag, side);
        context.check_bound_recipe(&recipe).unwrap();
        bounds.extend(recipe.bounds);
    }
    let clause = clause(&[
        RealArithmeticContext::invert(upper.literal),
        RealArithmeticContext::invert(lower.literal),
    ]);
    let evidence = RealArithmeticEvidence::Conflict {
        clause: clause.clone(),
        rows: Box::new([]),
        bounds: bounds.into_boxed_slice(),
        premises: vec![
            RealPremise {
                tag: 0,
                multiplier: q("1"),
            },
            RealPremise {
                tag: 1,
                multiplier: q("1"),
            },
        ]
        .into_boxed_slice(),
    };
    (context, evidence, clause)
}
#[test]
fn integer_leaf_farkas_over_original_rounded_bounds_is_checked() {
    let (context, evidence, clause) = leaf_fixture();
    assert_eq!(context.check(&evidence, &clause), Ok(()));
}
#[test]
fn integer_leaf_wrong_farkas_multiplier_is_refused() {
    let (context, mut evidence, clause) = leaf_fixture();
    let RealArithmeticEvidence::Conflict { premises, .. } = &mut evidence else {
        unreachable!()
    };
    premises[0].multiplier = q("-1");
    assert!(matches!(
        context.check(&evidence, &clause),
        Err(RealArithmeticRefusal::Farkas(_))
    ));
}
#[test]
fn integer_leaf_wrong_registered_bound_is_refused() {
    let (context, mut evidence, clause) = leaf_fixture();
    let RealArithmeticEvidence::Conflict { bounds, .. } = &mut evidence else {
        unreachable!()
    };
    bounds[0].value = q("1");
    assert_eq!(
        context.check(&evidence, &clause),
        Err(RealArithmeticRefusal::BoundChanged(0))
    );
}

fn real_split_fixture() -> (RealArithmeticContext, RealArithmeticEvidence, Clause) {
    let mut context = make_context(
        vec![
            node(RealNodeKind::Variable(0), RealSort::Real, &[]),
            numeral("0"),
            node(RealNodeKind::Equal, RealSort::Boolean, &[0, 1]),
        ],
        vec![2],
        1,
    );
    let sources = vec![
        RealSource::Split {
            origin: 2,
            relation: RealRelation::Less,
        },
        RealSource::Split {
            origin: 2,
            relation: RealRelation::Greater,
        },
        RealSource::Original(2),
    ];
    let literals = vec![literal(1), literal(2), literal(3)];
    for (&source, &literal) in sources.iter().zip(&literals) {
        context.bind_atom(source, literal).unwrap();
    }
    let clause = clause(&literals);
    let evidence = RealArithmeticEvidence::Split {
        clause: clause.clone(),
        sources: sources.into_boxed_slice(),
        literals: literals.into_boxed_slice(),
    };
    (context, evidence, clause)
}

#[test]
fn real_split_requires_all_three_sources() {
    for length in [0, 1, 2, 4] {
        let (context, mut evidence, clause) = real_split_fixture();
        assert_eq!(context.check(&evidence, &clause), Ok(()));
        let RealArithmeticEvidence::Split { sources, .. } = &mut evidence else {
            unreachable!()
        };
        *sources = sources.iter().copied().cycle().take(length).collect();
        assert_eq!(
            context.check(&evidence, &clause),
            Err(RealArithmeticRefusal::ClauseMismatch)
        );
    }
}

#[test]
fn integer_mode_after_a_binding_is_refused() {
    let (_, record) = rounded_fixture();
    let nodes = vec![
        node(RealNodeKind::Variable(0), RealSort::Real, &[]),
        node(RealNodeKind::Variable(1), RealSort::Real, &[]),
        numeral("2"),
        numeral("4"),
        node(RealNodeKind::Mul, RealSort::Real, &[2, 0]),
        node(RealNodeKind::Mul, RealSort::Real, &[3, 1]),
        node(RealNodeKind::Add, RealSort::Real, &[4, 5]),
        numeral("5"),
        node(RealNodeKind::LessEqual, RealSort::Boolean, &[6, 7]),
    ];
    let control = Rc::new(CheckControl::new(&CheckLimits::default()));
    let mut context = RealArithmeticContext::new_with_sources(
        nodes,
        RealRoots {
            assertions: Box::new([]),
            assumptions: Box::new([]),
        },
        (0..2).collect(),
        vec![8],
        control,
        usize::MAX,
    )
    .unwrap();
    context.bind_atom(record.source, record.literal).unwrap();
    assert_eq!(
        context.enable_integer_mode((0..2).collect()),
        Err(RealArithmeticRefusal::IntegerVariable)
    );
}
#[test]
fn an_integer_source_bound_to_a_second_literal_is_refused() {
    let (mut context, record) = rounded_fixture();
    context.bind_integer_atom(&record).unwrap();
    for literal in [
        literal(4),
        SatLiteral {
            variable: record.literal.variable,
            positive: false,
        },
    ] {
        let mut again = record.clone();
        again.literal = literal;
        assert_eq!(
            context.bind_integer_atom(&again),
            Err(RealArithmeticRefusal::SourceBindingMismatch),
            "{literal:?}"
        );
    }
    assert_eq!(context.bind_integer_atom(&record), Ok(()));
}

/// Binding many integer atoms of distinct sources, then each again, reads at
/// most two held entries per binding: a lookup reads its own source's
/// entries, not every binding held.
#[test]
fn integer_binding_lookups_read_only_their_source() {
    let mut context = make_context(
        vec![node(RealNodeKind::Variable(0), RealSort::Real, &[])],
        Vec::new(),
        1,
    );
    let records: Vec<_> = (0..300u32)
        .map(|index| {
            synthetic(
                index,
                index + 1,
                &[(0, "1")],
                &index.to_string(),
                RealRelation::LessEqual,
            )
        })
        .collect();
    for record in records.iter().chain(&records) {
        assert_eq!(context.bind_integer_atom(record), Ok(()));
    }
    let reads = context.integer_reads.get();
    assert!(reads <= 2 * 2 * records.len(), "{reads} entries read");
    let moved = IntegerAtomRecord {
        literal: literal(1000),
        ..records[5].clone()
    };
    assert_eq!(
        context.bind_integer_atom(&moved),
        Err(RealArithmeticRefusal::SourceBindingMismatch)
    );
    assert_eq!(
        context.bind_atom(records[7].source, records[7].literal),
        Ok(())
    );
    assert!(context.integer_split(&[records[3].source], &[records[3].literal]));
    assert!(!context.integer_split(&[records[3].source], &[literal(999)]));
    for record in &records {
        assert_eq!(
            context.integer_shape(record.source, record.literal),
            Ok(Canonical {
                terms: record.terms.clone(),
                value: record.value.clone(),
                relation: record.relation,
            })
        );
    }
}

/// `x0 - x1 = 0`, `x0 + x1 <= 1` and `x0 + x1 >= 1` over integers: rationally feasible at
/// `x0 = x1 = 1/2`, refuted by the cuts `2 x0 <= 1 => x0 <= 0` and `-2 x0 <= -1 => x0 >= 1`.
fn cut_fixture() -> (RealArithmeticContext, RealArithmeticEvidence, Clause) {
    let nodes = vec![
        node(RealNodeKind::Variable(0), RealSort::Real, &[]),
        node(RealNodeKind::Variable(1), RealSort::Real, &[]),
    ];
    let mut context = make_context(nodes, Vec::new(), 2);
    let equal = synthetic(0, 1, &[(0, "1"), (1, "-1")], "0", RealRelation::Equal);
    let upper = synthetic(1, 2, &[(0, "1"), (1, "1")], "1", RealRelation::LessEqual);
    let lower = synthetic(2, 3, &[(0, "1"), (1, "1")], "1", RealRelation::GreaterEqual);
    let bound = |record: &IntegerAtomRecord, row: u32, tag: u32, side: LraSide| RealBound {
        tag,
        source: record.source,
        literal: record.literal,
        variable: Some(row),
        terms: record.terms.clone(),
        side,
        value: record.value.clone(),
        strict: false,
    };
    let mut bounds = Vec::new();
    for (record, row, sides) in [
        (&equal, 2, vec![(0, LraSide::Lower), (1, LraSide::Upper)]),
        (&upper, 3, vec![(2, LraSide::Upper)]),
        (&lower, 3, vec![(3, LraSide::Lower)]),
    ] {
        context.bind_integer_atom(record).unwrap();
        let recipe = RealBoundRecipe {
            source: record.source,
            literal: record.literal,
            row: Some(row),
            bounds: sides
                .into_iter()
                .map(|(tag, side)| bound(record, row, tag, side))
                .collect(),
        };
        context.check_bound_recipe(&recipe).unwrap();
        bounds.extend(recipe.bounds);
    }
    let premise = |tag: u32, multiplier: &str| RealPremise {
        tag,
        multiplier: q(multiplier),
    };
    let cuts = vec![
        RealCut {
            tag: 10,
            terms: Box::new([(0, q("1"))]),
            side: LraSide::Upper,
            value: q("0"),
            combination: Box::new([premise(2, "1"), premise(1, "1")]),
        },
        RealCut {
            tag: 11,
            terms: Box::new([(0, q("1"))]),
            side: LraSide::Lower,
            value: q("1"),
            combination: Box::new([premise(3, "1"), premise(0, "1")]),
        },
    ];
    let clause = clause(&[
        RealArithmeticContext::invert(equal.literal),
        RealArithmeticContext::invert(upper.literal),
        RealArithmeticContext::invert(lower.literal),
    ]);
    let rows = [(2, &equal), (3, &upper)]
        .into_iter()
        .map(|(slack, record)| RealRow {
            slack,
            terms: record.terms.clone(),
        })
        .collect();
    let evidence = RealArithmeticEvidence::CutConflict {
        clause: clause.clone(),
        rows,
        bounds: bounds.into_boxed_slice(),
        cuts: cuts.into_boxed_slice(),
        premises: Box::new([premise(10, "1"), premise(11, "1")]),
    };
    (context, evidence, clause)
}

fn cut_conflict_cuts(evidence: &mut RealArithmeticEvidence) -> &mut Box<[RealCut]> {
    let RealArithmeticEvidence::CutConflict { cuts, .. } = evidence else {
        unreachable!()
    };
    cuts
}

#[test]
fn integer_cut_conflict_rounding_combinations_of_checked_bounds_is_checked() {
    let (context, evidence, clause) = cut_fixture();
    assert_eq!(context.check(&evidence, &clause), Ok(()));
}

#[test]
fn integer_cut_conflict_scaled_cut_is_checked() {
    let (context, mut evidence, clause) = cut_fixture();
    let cut = &mut cut_conflict_cuts(&mut evidence)[0];
    cut.terms = Box::new([(0, q("3"))]);
    cut.value = q("0");
    let RealArithmeticEvidence::CutConflict { premises, .. } = &mut evidence else {
        unreachable!()
    };
    premises[0].multiplier = q("1/3");
    assert_eq!(context.check(&evidence, &clause), Ok(()));
}

#[test]
fn integer_cut_conflict_refuses_cuts_beyond_their_rounding() {
    let (context, mut evidence, clause) = cut_fixture();
    cut_conflict_cuts(&mut evidence)[0].value = q("-1");
    assert_eq!(
        context.check(&evidence, &clause),
        Err(RealArithmeticRefusal::CutMismatch)
    );
    let (context, mut evidence, clause) = cut_fixture();
    cut_conflict_cuts(&mut evidence)[1].side = LraSide::Upper;
    assert_eq!(
        context.check(&evidence, &clause),
        Err(RealArithmeticRefusal::CutMismatch)
    );
}

#[test]
fn integer_cut_conflict_refuses_negative_or_fractional_combinations() {
    let (context, mut evidence, clause) = cut_fixture();
    cut_conflict_cuts(&mut evidence)[0].combination[1].multiplier = q("-1");
    assert_eq!(
        context.check(&evidence, &clause),
        Err(RealArithmeticRefusal::CutMismatch)
    );
    let (context, mut evidence, clause) = cut_fixture();
    let cut = &mut cut_conflict_cuts(&mut evidence)[0];
    cut.combination = Box::new([RealPremise {
        tag: 2,
        multiplier: q("1/3"),
    }]);
    assert_eq!(
        context.check(&evidence, &clause),
        Err(RealArithmeticRefusal::IntegerRounding)
    );
}

#[test]
fn integer_cut_conflict_requires_integer_variables() {
    let (mut context, evidence, clause) = cut_fixture();
    context.integer_variables.remove(&0);
    assert_eq!(
        context.check(&evidence, &clause),
        Err(RealArithmeticRefusal::IntegerVariable)
    );
}

#[test]
fn integer_cut_conflict_clause_names_every_combined_bound() {
    let (context, evidence, _) = cut_fixture();
    let short = clause(&[
        RealArithmeticContext::invert(literal(2)),
        RealArithmeticContext::invert(literal(3)),
    ]);
    let mut shortened = evidence.clone();
    let RealArithmeticEvidence::CutConflict { clause, .. } = &mut shortened else {
        unreachable!()
    };
    *clause = short.clone();
    assert_eq!(
        context.check(&shortened, &short),
        Err(RealArithmeticRefusal::ClauseMismatch)
    );
}

#[test]
fn integer_cut_conflict_refuses_cut_tags_of_checked_bounds() {
    let (context, mut evidence, clause) = cut_fixture();
    cut_conflict_cuts(&mut evidence)[0].tag = 2;
    assert_eq!(
        context.check(&evidence, &clause),
        Err(RealArithmeticRefusal::CutMismatch)
    );
}

/// The fixture refuted by `x0 <= 0`, then `x1 <= 0` from that cut and `x0 - x1 >= 0`, against `x0 + x1 >= 1`.
fn chained_cut_fixture() -> (RealArithmeticContext, RealArithmeticEvidence, Clause) {
    let (context, mut evidence, clause) = cut_fixture();
    let RealArithmeticEvidence::CutConflict { cuts, premises, .. } = &mut evidence else {
        unreachable!()
    };
    let first = cuts[0].clone();
    let chained = RealCut {
        tag: 12,
        terms: Box::new([(1, q("1"))]),
        side: LraSide::Upper,
        value: q("0"),
        combination: Box::new([
            RealPremise {
                tag: 10,
                multiplier: q("1"),
            },
            RealPremise {
                tag: 0,
                multiplier: q("1"),
            },
        ]),
    };
    *cuts = Box::new([first, chained]);
    *premises = Box::new([
        RealPremise {
            tag: 10,
            multiplier: q("1"),
        },
        RealPremise {
            tag: 12,
            multiplier: q("1"),
        },
        RealPremise {
            tag: 3,
            multiplier: q("1"),
        },
    ]);
    (context, evidence, clause)
}

#[test]
fn integer_cut_conflict_cuts_may_combine_earlier_cuts() {
    let (context, evidence, clause) = chained_cut_fixture();
    assert_eq!(context.check(&evidence, &clause), Ok(()));
}

#[test]
fn integer_cut_conflict_cuts_combine_only_cuts_listed_before_them() {
    let (context, mut evidence, clause) = chained_cut_fixture();
    cut_conflict_cuts(&mut evidence).reverse();
    assert_eq!(
        context.check(&evidence, &clause),
        Err(RealArithmeticRefusal::UnknownCheckedBound(10))
    );
    let (context, mut evidence, clause) = chained_cut_fixture();
    cut_conflict_cuts(&mut evidence)[1].combination[0].tag = 12;
    assert_eq!(
        context.check(&evidence, &clause),
        Err(RealArithmeticRefusal::UnknownCheckedBound(12))
    );
}
