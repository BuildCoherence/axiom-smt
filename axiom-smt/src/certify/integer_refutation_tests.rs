use super::*;
use crate::certify::real_arithmetic::{
    IntegerAtomRecord, IntegerRounding, RealBound, RealBoundRecipe, RealPremise, RealRelation,
    RealSource,
};
use crate::certify::real_eval::{
    RealNode, RealNodeKind, RealRational, RealRoot, RealRoots, RealSort,
};
use crate::certify::{lra_farkas::LraSide, Literal};
use crate::exact::{ExactInteger, ExactRational};
use crate::query::{CancellationToken, CheckLimits};

fn lit(variable: u32, positive: bool) -> SatLiteral {
    SatLiteral { variable, positive }
}

fn clause(values: &[SatLiteral]) -> Clause {
    values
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

fn roots(nodes: &[u32]) -> RealRoots {
    RealRoots {
        assertions: nodes
            .iter()
            .enumerate()
            .map(|(position, &node)| RealRoot { node, position })
            .collect(),
        assumptions: Box::new([]),
    }
}

fn assertion(position: usize, positive: bool) -> RealBooleanStep {
    RealBooleanStep::Assertion {
        position,
        literal: lit(1, positive),
        clause: vec![lit(1, positive)].into_boxed_slice(),
    }
}

fn boolean_stream() -> (IntegerRefutation, Rc<()>) {
    boolean_stream_with_roots(&[0, 1, 0])
}

fn boolean_stream_with_roots(originals: &[u32]) -> (IntegerRefutation, Rc<()>) {
    let control = Rc::new(CheckControl::new(&CheckLimits::default()));
    let mut context = RealArithmeticContext::new(
        vec![
            node(RealNodeKind::Variable(0), RealSort::Boolean, &[]),
            node(RealNodeKind::Not, RealSort::Boolean, &[0]),
        ],
        roots(originals),
        Vec::new(),
        control.clone(),
        usize::MAX,
    )
    .unwrap();
    context.bind_boolean_atom(0, lit(1, true)).unwrap();
    let binding = Rc::new(());
    let mut stream = IntegerRefutation::new(context, binding.clone(), control);
    if originals.contains(&1) {
        stream
            .boolean(&RealBooleanStep::Gate {
                node: 1,
                output: lit(1, false),
                arguments: vec![lit(1, true)].into_boxed_slice(),
                clauses: Box::new([]),
            })
            .unwrap();
    }
    (stream, binding)
}

fn bound_stream() -> (IntegerRefutation, RealArithmeticEvidence, Clause) {
    bound_stream_with_budget(usize::MAX)
}

fn bound_stream_with_budget(budget: usize) -> (IntegerRefutation, RealArithmeticEvidence, Clause) {
    let control = Rc::new(CheckControl::new(&CheckLimits::default()));
    let number = |value| RealNode {
        kind: RealNodeKind::RealNumeral,
        sort: RealSort::Real,
        args: Box::new([]),
        constant: Some(RealRational::parse(value).unwrap()),
    };
    let mut context = RealArithmeticContext::new(
        vec![
            node(RealNodeKind::Variable(0), RealSort::Real, &[]),
            number("0"),
            number("1"),
            node(RealNodeKind::LessEqual, RealSort::Boolean, &[0, 1]),
            node(RealNodeKind::GreaterEqual, RealSort::Boolean, &[0, 2]),
        ],
        roots(&[3, 4]),
        vec![0],
        control.clone(),
        budget,
    )
    .unwrap();
    let mut bounds = Vec::new();
    for (tag, source, variable, side, value) in [
        (11, 3, 1, LraSide::Upper, "0"),
        (12, 4, 2, LraSide::Lower, "1"),
    ] {
        let literal = lit(variable, true);
        context
            .bind_atom(RealSource::Original(source), literal)
            .unwrap();
        let bound = RealBound {
            tag,
            source: RealSource::Original(source),
            literal,
            variable: Some(0),
            terms: vec![(0, ExactRational::parse("1").unwrap())].into_boxed_slice(),
            side,
            value: ExactRational::parse(value).unwrap(),
            strict: false,
        };
        context
            .check_bound_recipe(&RealBoundRecipe {
                source: RealSource::Original(source),
                literal,
                row: Some(0),
                bounds: vec![bound.clone()].into_boxed_slice(),
            })
            .unwrap();
        bounds.push(bound);
    }
    let clause = clause(&[lit(1, false), lit(2, false)]);
    let evidence = RealArithmeticEvidence::Conflict {
        clause: clause.clone(),
        rows: Box::new([]),
        bounds: bounds.into_boxed_slice(),
        premises: [11, 12]
            .into_iter()
            .map(|tag| RealPremise {
                tag,
                multiplier: ExactRational::parse("1").unwrap(),
            })
            .collect(),
    };
    (
        IntegerRefutation::new(context, Rc::new(()), control),
        evidence,
        clause,
    )
}

#[test]
fn checked_empty_clause_is_required_for_completion() {
    let (mut stream, _) = boolean_stream();
    stream.boolean(&assertion(0, true)).unwrap();
    assert_eq!(
        stream.finish().unwrap_err(),
        CertificateError::FinalConflictExpected
    );
    assert_eq!(
        stream.finish().unwrap_err(),
        CertificateError::StreamPoisoned
    );
}

#[test]
fn boolean_refutation_keeps_exact_occurrences_and_binding() {
    let (mut stream, binding) = boolean_stream();
    stream.boolean(&assertion(0, true)).unwrap();
    stream.boolean(&assertion(1, false)).unwrap();
    stream.boolean(&assertion(2, true)).unwrap();
    let yes = stream.accepted_clause(&[lit(1, true)]).unwrap();
    let no = stream.accepted_clause(&[lit(1, false)]).unwrap();
    stream
        .rup(&Vec::new().into_boxed_slice(), &[yes, no])
        .unwrap();
    let receipt = stream.finish().unwrap();
    assert_eq!(receipt.support(), &[1, 2]);
    assert!(receipt.verifies(&binding, &CheckControl::new(&CheckLimits::default())));
    assert!(!receipt.verifies(&Rc::new(()), &CheckControl::new(&CheckLimits::default())));
    assert_eq!(
        stream.finish().unwrap_err(),
        CertificateError::AlreadyFinalized
    );
    assert!(stream.accepted_clause(&[]).is_none());
}

#[test]
fn duplicate_originals_require_sequential_occurrence_admission() {
    for repeated in [false, true] {
        let (mut stream, _) = boolean_stream_with_roots(&[0, 0, 1]);
        let position = if repeated {
            stream.boolean(&assertion(0, true)).unwrap();
            0
        } else {
            1
        };
        assert_eq!(
            stream.boolean(&assertion(position, true)),
            Err(CertificateError::InvalidOriginalRoot)
        );
        assert!(stream.accepted_clause(&[lit(1, true)]).is_none());
        assert_eq!(
            stream.finish().unwrap_err(),
            CertificateError::StreamPoisoned
        );
    }

    let (mut stream, _) = boolean_stream_with_roots(&[0, 0, 1]);
    stream.boolean(&assertion(0, true)).unwrap();
    stream.boolean(&assertion(1, true)).unwrap();
    stream.boolean(&assertion(2, false)).unwrap();
    let yes = stream.accepted_clause(&[lit(1, true)]).unwrap();
    let no = stream.accepted_clause(&[lit(1, false)]).unwrap();
    stream
        .rup(&Vec::new().into_boxed_slice(), &[yes, no])
        .unwrap();
    assert_eq!(stream.finish().unwrap().support(), &[1, 2]);
}

#[test]
fn arithmetic_refutation_requires_checked_conflict_and_boolean_roots() {
    let (mut stream, evidence, conflict) = bound_stream();
    for (position, variable) in [(0, 1), (1, 2)] {
        stream
            .boolean(&RealBooleanStep::Assertion {
                position,
                literal: lit(variable, true),
                clause: vec![lit(variable, true)].into_boxed_slice(),
            })
            .unwrap();
    }
    stream.arithmetic(&evidence, &conflict).unwrap();
    let yes = stream.accepted_clause(&[lit(1, true)]).unwrap();
    let other = stream.accepted_clause(&[lit(2, true)]).unwrap();
    let conflict = stream
        .accepted_clause(&[lit(2, false), lit(1, false)])
        .unwrap();
    stream
        .arithmetic(&evidence, &clause(&[lit(1, false), lit(2, false)]))
        .unwrap();
    assert_eq!(
        stream.accepted_clause(&[lit(1, false), lit(2, false)]),
        Some(conflict)
    );
    stream
        .rup(&Vec::new().into_boxed_slice(), &[yes, other, conflict])
        .unwrap();
    assert_eq!(stream.finish().unwrap().support(), &[0, 1]);
}

#[test]
fn malformed_arithmetic_never_registers_a_clause() {
    let mut checks = Vec::new();
    let (mut stream, mut evidence, conflict) = bound_stream();
    let RealArithmeticEvidence::Conflict { premises, .. } = &mut evidence else {
        unreachable!()
    };
    premises[0].multiplier = ExactRational::parse("2").unwrap();
    checks.push((
        "coefficient",
        refuses_arithmetic(&mut stream, &evidence, &conflict),
    ));
    for omitted in 0..2 {
        let (mut stream, mut evidence, conflict) = bound_stream();
        let RealArithmeticEvidence::Conflict { premises, .. } = &mut evidence else {
            unreachable!()
        };
        *premises = vec![premises[1 - omitted].clone()].into_boxed_slice();
        checks.push((
            "explanation premise",
            refuses_arithmetic(&mut stream, &evidence, &conflict),
        ));
    }
    for negative in [false, true] {
        let (mut golden, evidence, conflict) = signed_bound_stream(negative);
        assert!(golden.arithmetic(&evidence, &conflict).is_ok());
        let (mut stream, mut evidence, conflict) = signed_bound_stream(negative);
        let RealArithmeticEvidence::Conflict { bounds, .. } = &mut evidence else {
            unreachable!()
        };
        bounds[usize::from(negative)].value =
            ExactRational::parse(if negative { "1" } else { "0" }).unwrap();
        checks.push((
            "signed integer rounding",
            refuses_arithmetic(&mut stream, &evidence, &conflict),
        ));
    }
    let (mut golden, evidence, split) = guarded_integer_split();
    assert!(golden.arithmetic(&evidence, &split).is_ok());
    let (mut stream, mut evidence, _) = guarded_integer_split();
    let unguarded = clause(&[lit(1, true), lit(2, true)]);
    let RealArithmeticEvidence::Split {
        clause,
        sources,
        literals,
    } = &mut evidence
    else {
        unreachable!()
    };
    *clause = unguarded.clone();
    *sources = sources[..2].into();
    *literals = literals[..2].into();
    checks.push((
        "disequality equality guard",
        refuses_arithmetic(&mut stream, &evidence, &unguarded),
    ));
    assert!(checks.iter().all(|(_, refused)| *refused), "{checks:?}");
}

#[test]
fn bounded_arithmetic_retains_incompleteness_without_acceptance() {
    let (mut stream, evidence, conflict) = bound_stream_with_budget(1);
    assert_eq!(
        stream.arithmetic(&evidence, &conflict),
        Err(CertificateError::InvalidTheoryLemma)
    );
    assert_eq!(
        stream.semantic_refusal(),
        Some(&RealArithmeticRefusal::Incomplete)
    );
    assert!(stream
        .accepted_clause(&[lit(1, false), lit(2, false)])
        .is_none());
    assert_eq!(
        stream.finish().unwrap_err(),
        CertificateError::StreamPoisoned
    );
    assert_eq!(
        stream.semantic_refusal(),
        Some(&RealArithmeticRefusal::Incomplete)
    );
}

#[test]
fn stopped_boolean_admission_retains_its_context_cause() {
    let (mut stream, _) = boolean_stream();
    let token = CancellationToken::new();
    stream
        .context_mut()
        .rebind_control(Rc::new(CheckControl::new(&CheckLimits {
            timeout: None,
            cancellation: Some(token.clone()),
        })));
    token.cancel();
    assert_eq!(
        stream.boolean(&assertion(0, true)),
        Err(CertificateError::InvalidTheoryLemma)
    );
    assert_eq!(
        stream.semantic_refusal(),
        Some(&RealArithmeticRefusal::Stopped(
            crate::check_control::StopReason::Cancelled
        ))
    );
    assert!(stream.accepted_clause(&[lit(1, true)]).is_none());
    assert!(stream.finish().is_err());
}

#[test]
fn unbound_units_and_unsupported_roots_are_refused() {
    for step in [
        assertion(0, false),
        assertion(7, true),
        RealBooleanStep::Assumption {
            position: 0,
            literal: lit(1, true),
            clause: vec![lit(1, true)].into_boxed_slice(),
        },
        RealBooleanStep::Lemma {
            position: 0,
            literal: lit(1, true),
            clause: vec![lit(1, true)].into_boxed_slice(),
        },
    ] {
        let (mut stream, _) = boolean_stream();
        assert!(stream.boolean(&step).is_err());
        assert!(stream.accepted_clause(&[lit(1, true)]).is_none());
        assert!(stream.finish().is_err());
    }
}

#[test]
fn rup_refuses_unknown_atoms_and_non_sat_atoms() {
    for candidate in [
        clause(&[lit(99, true)]),
        vec![Literal {
            atom: AtomRef::Fresh(super::super::schema::FreshAtomId::new(0)),
            positive: true,
        }]
        .into_boxed_slice(),
    ] {
        let (mut stream, _) = boolean_stream();
        stream.boolean(&assertion(0, true)).unwrap();
        let yes = stream.accepted_clause(&[lit(1, true)]).unwrap();
        assert_eq!(
            stream.rup(&candidate, &[yes]),
            Err(CertificateError::InvalidRupClause)
        );
        assert!(stream.finish().is_err());
    }
}

#[test]
fn rup_refuses_foreign_future_duplicate_and_missing_hints() {
    for case in 0..4 {
        let (mut stream, _) = boolean_stream();
        stream.boolean(&assertion(0, true)).unwrap();
        let yes = stream.accepted_clause(&[lit(1, true)]).unwrap();
        let hints = match case {
            0 => {
                let (mut foreign, _) = boolean_stream();
                foreign.boolean(&assertion(0, true)).unwrap();
                vec![foreign.accepted_clause(&[lit(1, true)]).unwrap()]
            }
            1 => vec![AcceptedClauseId::new(
                AcceptedStepId::new(stream.stream, StepId::new(99)),
                0,
            )],
            2 => vec![yes, yes],
            _ => Vec::new(),
        };
        assert!(stream.rup(&Vec::new().into_boxed_slice(), &hints).is_err());
        assert!(stream.finish().is_err());
    }
}

#[test]
fn deletion_preserves_accepted_descendant_ancestry() {
    let (mut stream, _) = boolean_stream();
    stream.boolean(&assertion(0, true)).unwrap();
    stream.boolean(&assertion(1, false)).unwrap();
    let yes = stream.accepted_clause(&[lit(1, true)]).unwrap();
    let no = stream.accepted_clause(&[lit(1, false)]).unwrap();
    stream
        .rup(&Vec::new().into_boxed_slice(), &[yes, no])
        .unwrap();
    stream.delete(&[yes, no]).unwrap();
    assert!(stream.accepted_clause(&[lit(1, true)]).is_none());
    assert_eq!(stream.finish().unwrap().support(), &[0, 1]);
}

#[test]
fn deleted_and_duplicate_deletions_are_refused() {
    for duplicate in [false, true] {
        let (mut stream, _) = boolean_stream();
        stream.boolean(&assertion(0, true)).unwrap();
        let yes = stream.accepted_clause(&[lit(1, true)]).unwrap();
        if duplicate {
            assert_eq!(
                stream.delete(&[yes, yes]),
                Err(CertificateError::DuplicateDeletion)
            );
        } else {
            stream.delete(&[yes]).unwrap();
            assert!(stream.rup(&clause(&[lit(1, true)]), &[yes]).is_err());
        }
        assert!(stream.finish().is_err());
    }
}

#[test]
fn cancellation_prevents_completion_and_receipt_use() {
    let (mut stream, binding) = boolean_stream();
    stream.boolean(&assertion(0, true)).unwrap();
    stream.boolean(&assertion(1, false)).unwrap();
    let yes = stream.accepted_clause(&[lit(1, true)]).unwrap();
    let no = stream.accepted_clause(&[lit(1, false)]).unwrap();
    stream
        .rup(&Vec::new().into_boxed_slice(), &[yes, no])
        .unwrap();
    let token = CancellationToken::new();
    let stopped = Rc::new(CheckControl::new(&CheckLimits {
        timeout: None,
        cancellation: Some(token.clone()),
    }));
    let receipt = stream.finish().unwrap();
    token.cancel();
    assert!(!receipt.verifies(&binding, &stopped));
    let (mut stream, _) = boolean_stream();
    stream.boolean(&assertion(0, true)).unwrap();
    stream.boolean(&assertion(1, false)).unwrap();
    let yes = stream.accepted_clause(&[lit(1, true)]).unwrap();
    let no = stream.accepted_clause(&[lit(1, false)]).unwrap();
    stream
        .rup(&Vec::new().into_boxed_slice(), &[yes, no])
        .unwrap();
    stream.control = stopped;
    assert!(stream.finish().is_err());
}

#[test]
fn sibling_rounds_with_identical_roots_and_step_numbers_keep_distinct_bindings() {
    let (mut first, first_binding) = boolean_stream_with_roots(&[0, 1]);
    let (mut second, second_binding) = boolean_stream_with_roots(&[0, 1]);
    for stream in [&mut first, &mut second] {
        stream.boolean(&assertion(0, true)).unwrap();
        stream.boolean(&assertion(1, false)).unwrap();
    }
    let first_yes = first.accepted_clause(&[lit(1, true)]).unwrap();
    let second_yes = second.accepted_clause(&[lit(1, true)]).unwrap();
    assert_eq!(first_yes.premise.step(), second_yes.premise.step());
    assert_eq!(first_yes.index, second_yes.index);
    assert_ne!(first_yes, second_yes);
    for stream in [&mut first, &mut second] {
        let yes = stream.accepted_clause(&[lit(1, true)]).unwrap();
        let no = stream.accepted_clause(&[lit(1, false)]).unwrap();
        stream.rup(&clause(&[]), &[yes, no]).unwrap();
    }
    let first_receipt = first.finish().unwrap();
    let second_receipt = second.finish().unwrap();
    let control = CheckControl::new(&CheckLimits::default());
    assert_eq!(first_receipt.support(), second_receipt.support());
    assert!(first_receipt.verifies(&first_binding, &control));
    assert!(second_receipt.verifies(&second_binding, &control));
    assert!(!first_receipt.verifies(&second_binding, &control));
    assert!(!second_receipt.verifies(&first_binding, &control));
}

#[test]
fn a_branch_local_empty_clause_cannot_refute_the_full_query() {
    let (mut branch, branch_binding) = boolean_stream_with_roots(&[0, 1]);
    branch.boolean(&assertion(0, true)).unwrap();
    branch.boolean(&assertion(1, false)).unwrap();
    let yes = branch.accepted_clause(&[lit(1, true)]).unwrap();
    let no = branch.accepted_clause(&[lit(1, false)]).unwrap();
    branch.rup(&clause(&[]), &[yes, no]).unwrap();
    let local_empty = branch.accepted_clause(&[]).unwrap();
    let receipt = branch.finish().unwrap();
    let control = CheckControl::new(&CheckLimits::default());
    assert!(receipt.verifies(&branch_binding, &control));

    let (mut query, query_binding) = boolean_stream_with_roots(&[0]);
    query.boolean(&assertion(0, true)).unwrap();
    assert!(!receipt.verifies(&query_binding, &control));
    assert!(query.rup(&clause(&[]), &[local_empty]).is_err());
    assert!(query.accepted_clause(&[]).is_none());
    assert!(query.finish().is_err());
}

#[test]
fn arithmetic_conflict_without_each_original_premise_is_refused() {
    for omitted in 0..2 {
        let (mut stream, mut evidence, conflict) = bound_stream();
        let RealArithmeticEvidence::Conflict { premises, .. } = &mut evidence else {
            unreachable!()
        };
        *premises = premises
            .iter()
            .enumerate()
            .filter(|(position, _)| *position != omitted)
            .map(|(_, premise)| premise.clone())
            .collect();
        assert!(stream.arithmetic(&evidence, &conflict).is_err());
        assert!(stream
            .accepted_clause(&[lit(1, false), lit(2, false)])
            .is_none());
        assert!(stream.finish().is_err());
    }
}

fn refuses_arithmetic(
    stream: &mut IntegerRefutation,
    evidence: &RealArithmeticEvidence,
    candidate: &Clause,
) -> bool {
    let result = stream.arithmetic(evidence, candidate);
    let literals: Vec<_> = candidate
        .iter()
        .map(|literal| {
            let AtomRef::SatVariable(variable) = literal.atom else {
                unreachable!()
            };
            lit(variable, literal.positive)
        })
        .collect();
    let registered = stream.accepted_clause(&literals).is_some();
    let finished = stream.finish().is_ok();
    result == Err(CertificateError::InvalidTheoryLemma) && !registered && !finished
}

fn integer_record(
    source: RealSource,
    variable: u32,
    value: &str,
    relation: RealRelation,
) -> IntegerAtomRecord {
    IntegerAtomRecord {
        source,
        literal: lit(variable, true),
        rounding: (!matches!(source, RealSource::IntegerSynthetic(_))).then_some(IntegerRounding {
            scale: ExactInteger::from(1),
            gcd: ExactInteger::from(1),
        }),
        terms: vec![(0, ExactRational::parse("1").unwrap())].into_boxed_slice(),
        value: ExactRational::parse(value).unwrap(),
        relation,
    }
}

fn integer_context(
    nodes: Vec<RealNode>,
    sources: Vec<u32>,
) -> (RealArithmeticContext, Rc<CheckControl>) {
    let control = Rc::new(CheckControl::new(&CheckLimits::default()));
    let mut context = RealArithmeticContext::new_with_sources(
        nodes,
        roots(&[]),
        vec![0],
        sources,
        control.clone(),
        usize::MAX,
    )
    .unwrap();
    context
        .enable_integer_mode([0].into_iter().collect())
        .unwrap();
    (context, control)
}

fn numeral(value: &str) -> RealNode {
    RealNode {
        kind: RealNodeKind::RealNumeral,
        sort: RealSort::Real,
        args: Box::new([]),
        constant: Some(RealRational::parse(value).unwrap()),
    }
}

fn signed_bound_stream(negative: bool) -> (IntegerRefutation, RealArithmeticEvidence, Clause) {
    let lower = if negative {
        node(RealNodeKind::LessEqual, RealSort::Boolean, &[0, 2])
    } else {
        node(RealNodeKind::GreaterEqual, RealSort::Boolean, &[0, 1])
    };
    let (mut context, control) = integer_context(
        vec![
            node(RealNodeKind::Variable(0), RealSort::Real, &[]),
            numeral("0"),
            numeral("-1"),
            node(RealNodeKind::LessThan, RealSort::Boolean, &[0, 1]),
            lower,
        ],
        vec![3, 4],
    );
    let records = [
        integer_record(RealSource::Original(3), 1, "-1", RealRelation::LessEqual),
        integer_record(
            RealSource::Original(4),
            2,
            if negative { "-1" } else { "0" },
            if negative {
                RealRelation::LessEqual
            } else {
                RealRelation::GreaterEqual
            },
        ),
    ];
    let literals = [lit(1, true), lit(2, !negative)];
    let mut bounds = Vec::new();
    for (position, record) in records.iter().enumerate() {
        context.bind_integer_atom(record).unwrap();
        context.bind_atom(record.source, record.literal).unwrap();
        let bound = RealBound {
            tag: position as u32,
            source: record.source,
            literal: literals[position],
            variable: Some(0),
            terms: vec![(0, ExactRational::parse("1").unwrap())].into_boxed_slice(),
            side: if position == 0 {
                LraSide::Upper
            } else {
                LraSide::Lower
            },
            value: ExactRational::parse(if position == 0 || negative { "-1" } else { "0" })
                .unwrap(),
            strict: position == 1 && negative,
        };
        context
            .check_bound_recipe(&RealBoundRecipe {
                source: record.source,
                literal: literals[position],
                row: Some(0),
                bounds: vec![bound.clone()].into_boxed_slice(),
            })
            .unwrap();
        bounds.push(bound);
    }
    let candidate = clause(&literals.map(|literal| lit(literal.variable, !literal.positive)));
    let evidence = RealArithmeticEvidence::Conflict {
        clause: candidate.clone(),
        rows: Box::new([]),
        bounds: bounds.into_boxed_slice(),
        premises: (0..2)
            .map(|tag| RealPremise {
                tag,
                multiplier: ExactRational::parse("1").unwrap(),
            })
            .collect(),
    };
    (
        IntegerRefutation::new(context, Rc::new(()), control),
        evidence,
        candidate,
    )
}

fn guarded_integer_split() -> (IntegerRefutation, RealArithmeticEvidence, Clause) {
    let (mut context, control) = integer_context(
        vec![
            node(RealNodeKind::Variable(0), RealSort::Real, &[]),
            numeral("0"),
            node(RealNodeKind::Equal, RealSort::Boolean, &[0, 1]),
        ],
        vec![2],
    );
    let records = [
        integer_record(
            RealSource::IntegerSynthetic(0),
            1,
            "-1",
            RealRelation::LessEqual,
        ),
        integer_record(
            RealSource::IntegerSynthetic(1),
            2,
            "1",
            RealRelation::GreaterEqual,
        ),
        integer_record(RealSource::Original(2), 3, "0", RealRelation::Equal),
    ];
    for record in &records {
        context.bind_integer_atom(record).unwrap();
    }
    let literals: Box<[_]> = records.iter().map(|record| record.literal).collect();
    let candidate = clause(&literals);
    let evidence = RealArithmeticEvidence::Split {
        clause: candidate.clone(),
        sources: records.iter().map(|record| record.source).collect(),
        literals,
    };
    (
        IntegerRefutation::new(context, Rc::new(()), control),
        evidence,
        candidate,
    )
}
