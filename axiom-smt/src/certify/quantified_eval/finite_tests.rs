use std::cell::Cell;
use std::rc::Rc;
use std::time::{Duration, Instant};

use crate::certify::candidate::{CandidateBuilder, DomainCoverage, ExactValue, FunctionRow};
use crate::query::quantified::{FixtureNode, QuantifiedFixtureBuilder};
use crate::query::{CancellationToken, CheckLimits};
use crate::session::Session;
use crate::term::Declaration;

use super::*;

struct Fixture {
    seed: QuerySnapshot,
    u: Sort,
    v: Sort,
    p: Declaration,
    q: Declaration,
    f: Declaration,
    mixed: Declaration,
    guard: Declaration,
}

#[derive(Clone)]
struct Tables {
    f: [usize; 2],
    p: [bool; 2],
    q: [[bool; 2]; 2],
}

impl Default for Tables {
    fn default() -> Self {
        Self {
            f: [1, 0],
            p: [true, false],
            q: [[true, false], [false, true]],
        }
    }
}

fn control() -> CheckControl {
    CheckControl::new(&CheckLimits::default())
}

#[test]
fn original_owner_is_part_of_the_finite_receipt_binding() {
    let fixture = Fixture::new();
    let capture = || {
        fixture.capture(|builder| {
            let body = builder
                .ground(Operator::BoolConst(true), fixture.seed.bool_sort(), &[])
                .unwrap();
            quantify(builder, &[], OriginalKind::Forall, &[fixture.u], body)
        })
    };
    let first = capture();
    let second = capture();
    assert_ne!(first.originals_owner(), second.originals_owner());
    let candidate = fixture.candidate(&first, &Tables::default());
    assert!(matches!(
        evaluate_finite(&second, &candidate, &control(), EvaluationBudget::default()),
        Err(EvaluationFailure::Lookup(OriginalLookupError::WrongCapture))
    ));
}

#[test]
fn missing_binder_universe_is_refused_without_indexing() {
    let fixture = Fixture::new();
    let snapshot = fixture.capture(|builder| {
        let body = builder
            .ground(Operator::BoolConst(true), fixture.seed.bool_sort(), &[])
            .unwrap();
        quantify(builder, &[], OriginalKind::Forall, &[fixture.u], body)
    });
    let candidate = fixture.candidate(&snapshot, &Tables::default());
    let control = control();
    let mut poller = Poller::new(&control);
    let checked = qf_uf::validate_candidate(&snapshot, candidate.candidate(), &mut poller).unwrap();
    let originals = candidate
        .candidate()
        .binding()
        .originals(&snapshot)
        .unwrap();
    let root = originals.assertions().next().unwrap().root;
    let mut evaluator = Evaluator {
        snapshot: &snapshot,
        candidate: candidate.candidate(),
        checked: &checked,
        originals,
        control: &control,
        budget: EvaluationBudget::default(),
        universes: HashMap::new(),
        environments: Environments::default(),
        cache: HashMap::new(),
        cache_log: Vec::new(),
        storage: Poller::bounded(&control, FINITE_MEMORY_BYTES),
        argument_values: Vec::new(),
        distinct_marks: Vec::new(),
        distinct_epoch: 0,
        witnesses: Vec::new(),
        visited_assignments: 0,
        visited_nodes: 0,
    };
    let root = evaluator.node(root).unwrap();
    assert!(
        matches!(evaluator.evaluate(root), Err(EvaluationFailure::Refused(EvaluationRefusal::MissingUniverse(sort))) if sort == fixture.u)
    );
}

impl Fixture {
    fn new() -> Self {
        let mut session = Session::new();
        let u = session.declare_sort("U").unwrap();
        let v = session.declare_sort("V").unwrap();
        let p = session.declare("p", &[u], session.bool_sort()).unwrap();
        let q = session.declare("q", &[u, u], session.bool_sort()).unwrap();
        let f = session.declare("f", &[u], u).unwrap();
        let mixed = session
            .declare("mixed", &[u, v], session.bool_sort())
            .unwrap();
        let guard = session.declare("guard", &[], session.bool_sort()).unwrap();
        let yes = session.bool_const(true).unwrap();
        session.assert(yes, None).unwrap();
        session.assert(yes, None).unwrap();
        let guard_term = session.apply(guard, &[]).unwrap();
        let seed = session
            .prepare_query(&[guard_term, guard_term], CheckLimits::default())
            .unwrap();
        Self {
            seed,
            u,
            v,
            p,
            q,
            f,
            mixed,
            guard,
        }
    }

    fn capture(
        &self,
        build: impl FnOnce(&mut QuantifiedFixtureBuilder<'_>) -> FixtureNode,
    ) -> QuerySnapshot {
        let mut builder = QuantifiedFixtureBuilder::new(&self.seed).unwrap();
        let root = build(&mut builder);
        builder
            .assertion(self.seed.assertions()[0].id, root)
            .unwrap();
        builder.finish(&control()).unwrap()
    }

    fn builder(&self, snapshot: &QuerySnapshot, tables: &Tables) -> CandidateBuilder {
        let mut builder = CandidateBuilder::new(snapshot).unwrap();
        let booleans = [
            builder.value(ExactValue::Bool(false)),
            builder.value(ExactValue::Bool(true)),
        ];
        let values = [
            builder.value(ExactValue::Uninterpreted {
                sort: self.u,
                ordinal: 0,
            }),
            builder.value(ExactValue::Uninterpreted {
                sort: self.u,
                ordinal: 1,
            }),
        ];
        let other = builder.value(ExactValue::Uninterpreted {
            sort: self.v,
            ordinal: 0,
        });
        builder.domain(self.u, values.to_vec());
        builder.domain(self.v, vec![other]);
        builder.interpretation(
            self.p,
            Some(booleans[0]),
            (0..2)
                .map(|x| FunctionRow::new(vec![values[x]], booleans[usize::from(tables.p[x])]))
                .collect(),
        );
        builder.interpretation(
            self.f,
            Some(values[0]),
            (0..2)
                .map(|x| FunctionRow::new(vec![values[x]], values[tables.f[x]]))
                .collect(),
        );
        builder.interpretation(
            self.q,
            Some(booleans[0]),
            (0..2)
                .flat_map(|x| {
                    (0..2).map(move |y| {
                        FunctionRow::new(
                            vec![values[x], values[y]],
                            booleans[usize::from(tables.q[x][y])],
                        )
                    })
                })
                .collect(),
        );
        builder.interpretation(
            self.mixed,
            Some(booleans[0]),
            vec![FunctionRow::new(vec![values[1], other], booleans[1])],
        );
        builder.interpretation(self.guard, Some(booleans[1]), vec![]);
        for id in 0..snapshot.term_table().query_len() as u32 {
            let value = match snapshot.term_table().node(id).operator {
                Operator::BoolConst(value) => booleans[usize::from(value)],
                Operator::Apply(declaration) if declaration == self.guard => booleans[1],
                _ => panic!("unexpected seed term"),
            };
            builder.reconstructed_term(id, value);
        }
        builder
    }

    fn candidate(&self, snapshot: &QuerySnapshot, tables: &Tables) -> CandidateEnvelope {
        CandidateEnvelope::finite(self.builder(snapshot, tables).finish())
    }
}

fn op(
    builder: &mut QuantifiedFixtureBuilder<'_>,
    operator: Operator,
    bool_sort: Sort,
    arguments: &[FixtureNode],
) -> FixtureNode {
    builder.ground(operator, bool_sort, arguments).unwrap()
}

fn predicate(
    builder: &mut QuantifiedFixtureBuilder<'_>,
    declaration: Declaration,
    bool_sort: Sort,
    arguments: &[FixtureNode],
) -> FixtureNode {
    op(builder, Operator::Apply(declaration), bool_sort, arguments)
}

fn quantify(
    builder: &mut QuantifiedFixtureBuilder<'_>,
    outer: &[Sort],
    kind: OriginalKind,
    binders: &[Sort],
    body: FixtureNode,
) -> FixtureNode {
    builder.quantifier(outer, kind, binders, body).unwrap()
}

fn run(snapshot: &QuerySnapshot, candidate: &CandidateEnvelope) -> EvaluationOutcome {
    evaluate_finite(snapshot, candidate, &control(), EvaluationBudget::default()).unwrap()
}

fn truth(outcome: &EvaluationOutcome) -> bool {
    match outcome {
        EvaluationOutcome::Satisfied(_) => true,
        EvaluationOutcome::False { .. } => false,
        EvaluationOutcome::Unresolved(reason) => panic!("unexpected incomplete result: {reason:?}"),
    }
}

fn false_result(outcome: EvaluationOutcome) -> (RootEvaluation, FiniteEvaluation) {
    let EvaluationOutcome::False {
        obligation,
        evaluation,
    } = outcome
    else {
        panic!("expected false original")
    };
    assert!(!obligation.value);
    (obligation, evaluation)
}

fn assigned(candidate: &CandidateEnvelope, witness: &QuantifierWitness) -> Vec<ExactValue> {
    witness
        .assignment
        .iter()
        .map(|&value| *candidate.candidate().exact_value(value).unwrap())
        .collect()
}

fn finite_formula(fixture: &Fixture, implication: bool) -> QuerySnapshot {
    fixture.capture(|builder| {
        let boolean = fixture.seed.bool_sort();
        let x = builder.bound(&[fixture.u], 0).unwrap();
        let fx = builder
            .ground(Operator::Apply(fixture.f), fixture.u, &[x])
            .unwrap();
        let px = predicate(builder, fixture.p, boolean, &[x]);
        let pfx = predicate(builder, fixture.p, boolean, &[fx]);
        let body = if implication {
            op(builder, Operator::Implies, boolean, &[px, pfx])
        } else {
            let equal = op(builder, Operator::Equal, boolean, &[px, pfx]);
            op(builder, Operator::Not, boolean, &[equal])
        };
        quantify(builder, &[], OriginalKind::Forall, &[fixture.u], body)
    })
}

fn alternation_formula(fixture: &Fixture, universal_first: bool) -> QuerySnapshot {
    fixture.capture(|builder| {
        let inner = builder.bound(&[fixture.u, fixture.u], 0).unwrap();
        let outer = builder.bound(&[fixture.u, fixture.u], 1).unwrap();
        let arguments = if universal_first {
            [outer, inner]
        } else {
            [inner, outer]
        };
        let body = predicate(builder, fixture.q, fixture.seed.bool_sort(), &arguments);
        let inner_kind = if universal_first {
            OriginalKind::Exists
        } else {
            OriginalKind::Forall
        };
        let outer_kind = if universal_first {
            OriginalKind::Forall
        } else {
            OriginalKind::Exists
        };
        let inner = quantify(builder, &[fixture.u], inner_kind, &[fixture.u], body);
        quantify(builder, &[], outer_kind, &[fixture.u], inner)
    })
}

fn shadowing_formula(fixture: &Fixture) -> QuerySnapshot {
    fixture.capture(|builder| {
        let boolean = fixture.seed.bool_sort();
        let x = builder.bound(&[fixture.u, fixture.u], 1).unwrap();
        let y = builder.bound(&[fixture.u, fixture.u], 0).unwrap();
        let equal = op(builder, Operator::Equal, boolean, &[x, y]);
        let inner_x = builder
            .bound(&[fixture.u, fixture.u, fixture.u], 0)
            .unwrap();
        let p = predicate(builder, fixture.p, boolean, &[inner_x]);
        let inner = quantify(
            builder,
            &[fixture.u, fixture.u],
            OriginalKind::Forall,
            &[fixture.u],
            p,
        );
        let body = op(builder, Operator::Implies, boolean, &[equal, inner]);
        let middle = quantify(
            builder,
            &[fixture.u],
            OriginalKind::Forall,
            &[fixture.u],
            body,
        );
        quantify(builder, &[], OriginalKind::Forall, &[fixture.u], middle)
    })
}

fn reference(
    name: &str,
    fixture: &Fixture,
    snapshot: &QuerySnapshot,
    tables: Tables,
    flipped: Tables,
    expected: bool,
) {
    let candidate = fixture.candidate(snapshot, &tables);
    let outcome = run(snapshot, &candidate);
    assert_eq!(truth(&outcome), expected, "{name}");
    if !expected {
        let (obligation, evaluation) = false_result(outcome);
        assert_eq!(
            obligation.occurrence,
            InputOccurrence::Assertion(snapshot.assertions()[0].id)
        );
        assert!(obligation.source.is_some());
        assert_eq!(
            obligation.root,
            snapshot
                .original_view()
                .unwrap()
                .assertions()
                .next()
                .unwrap()
                .root
        );
        let witness = &evaluation.witnesses[obligation.witness.unwrap().0];
        assert!(matches!(
            witness.kind,
            WitnessKind::FalseUniversal | WitnessKind::ExhaustedExistential { .. }
        ));
        assert!(!evaluation.witnesses.is_empty());
    }
    let flipped = fixture.candidate(snapshot, &flipped);
    assert_eq!(
        truth(&run(snapshot, &flipped)),
        !expected,
        "flipped entry in {name}"
    );
}

#[test]
fn reference_eval_finite_sat_smt2() {
    let fixture = Fixture::new();
    let snapshot = finite_formula(&fixture, false);
    let mut flipped = Tables::default();
    flipped.f[0] = 0;
    reference(
        "eval-finite-sat.smt2",
        &fixture,
        &snapshot,
        Tables::default(),
        flipped,
        true,
    );
}

#[test]
fn reference_eval_finite_unsat_smt2() {
    let fixture = Fixture::new();
    let snapshot = finite_formula(&fixture, true);
    let mut flipped = Tables::default();
    flipped.f[0] = 0;
    reference(
        "eval-finite-unsat.smt2",
        &fixture,
        &snapshot,
        Tables::default(),
        flipped,
        false,
    );
}

#[test]
fn reference_eval_alternation_sat_smt2() {
    let fixture = Fixture::new();
    let snapshot = alternation_formula(&fixture, true);
    let mut flipped = Tables::default();
    flipped.q[0][0] = false;
    reference(
        "eval-alternation-sat.smt2",
        &fixture,
        &snapshot,
        Tables::default(),
        flipped,
        true,
    );
}

#[test]
fn reference_eval_alternation_unsat_smt2() {
    let fixture = Fixture::new();
    let snapshot = alternation_formula(&fixture, false);
    let mut flipped = Tables::default();
    flipped.q[0][1] = true;
    reference(
        "eval-alternation-unsat.smt2",
        &fixture,
        &snapshot,
        Tables::default(),
        flipped,
        false,
    );
}

#[test]
fn reference_eval_shadowing_sat_smt2() {
    let fixture = Fixture::new();
    let snapshot = shadowing_formula(&fixture);
    let tables = Tables {
        p: [true, true],
        ..Tables::default()
    };
    let mut flipped = tables.clone();
    flipped.p[1] = false;
    reference(
        "eval-shadowing-sat.smt2",
        &fixture,
        &snapshot,
        tables,
        flipped,
        true,
    );
}

#[test]
fn reference_eval_shadowing_unsat_smt2() {
    let fixture = Fixture::new();
    let snapshot = shadowing_formula(&fixture);
    let mut flipped = Tables::default();
    flipped.p[1] = true;
    reference(
        "eval-shadowing-unsat.smt2",
        &fixture,
        &snapshot,
        Tables::default(),
        flipped,
        false,
    );
}

#[test]
fn zero_axes_produce_exactly_one_empty_assignment() {
    let mut product = CartesianProduct::new(vec![]).unwrap();
    assert_eq!(product.remaining, 1);
    assert_eq!(product.next(), Some(vec![]));
    assert_eq!(product.next(), None);
}

#[test]
fn empty_axis_produces_no_assignment() {
    let mut product = CartesianProduct::new(vec![Arc::from([])]).unwrap();
    assert_eq!(product.next(), None);
}

#[test]
fn product_checks_overflow_before_walking() {
    assert_eq!(
        checked_product_size([usize::MAX, 2]),
        Err(EvaluationFailure::Refused(
            EvaluationRefusal::ProductOverflow
        ))
    );
    let fixture = Fixture::new();
    let snapshot = fixture.capture(|builder| {
        let yes = op(
            builder,
            Operator::BoolConst(true),
            fixture.seed.bool_sort(),
            &[],
        );
        quantify(
            builder,
            &[],
            OriginalKind::Forall,
            &vec![fixture.seed.bool_sort(); usize::BITS as usize],
            yes,
        )
    });
    let candidate = fixture.candidate(&snapshot, &Tables::default());
    assert_eq!(
        evaluate_finite(
            &snapshot,
            &candidate,
            &control(),
            EvaluationBudget::default()
        ),
        Err(EvaluationFailure::Refused(
            EvaluationRefusal::ProductOverflow
        ))
    );
}

#[test]
fn product_visits_every_pair_in_declaration_order() {
    let fixture = Fixture::new();
    let candidate = fixture.candidate(&fixture.seed, &Tables::default());
    let values = candidate.candidate().domains()[0].members.clone();
    let mut product =
        CartesianProduct::new(vec![Arc::from(values.clone()), Arc::from(values.clone())]).unwrap();
    let mut tuples = Vec::new();
    while let Some(tuple) = product.next() {
        tuples.push(tuple);
    }
    assert_eq!(
        tuples,
        vec![
            vec![values[0], values[0]],
            vec![values[0], values[1]],
            vec![values[1], values[0]],
            vec![values[1], values[1]]
        ]
    );
    assert_eq!(product.next(), None);
}

#[test]
fn environment_sensitive_cache_changes_body_under_two_assignments() {
    let fixture = Fixture::new();
    let snapshot = fixture.capture(|builder| {
        let boolean = fixture.seed.bool_sort();
        let b = builder.bound(&[boolean], 0).unwrap();
        let body = op(builder, Operator::Not, boolean, &[b]);
        quantify(builder, &[], OriginalKind::Forall, &[boolean], body)
    });
    let candidate = fixture.candidate(&snapshot, &Tables::default());
    let (root, evaluation) = false_result(run(&snapshot, &candidate));
    let witness = &evaluation.witnesses[root.witness.unwrap().0];
    assert_eq!(witness.kind, WitnessKind::FalseUniversal);
    assert_eq!(assigned(&candidate, witness), vec![ExactValue::Bool(true)]);
    assert_eq!(evaluation.visited_assignments, 2);
}

#[test]
fn off_diagonal_assignment_falsifies_a_two_variable_binder() {
    let fixture = Fixture::new();
    let snapshot = fixture.capture(|builder| {
        let x = builder.bound(&[fixture.u, fixture.u], 1).unwrap();
        let y = builder.bound(&[fixture.u, fixture.u], 0).unwrap();
        let body = predicate(builder, fixture.q, fixture.seed.bool_sort(), &[x, y]);
        quantify(
            builder,
            &[],
            OriginalKind::Forall,
            &[fixture.u, fixture.u],
            body,
        )
    });
    let candidate = fixture.candidate(&snapshot, &Tables::default());
    let (root, evaluation) = false_result(run(&snapshot, &candidate));
    assert_eq!(
        assigned(&candidate, &evaluation.witnesses[root.witness.unwrap().0]),
        vec![
            ExactValue::Uninterpreted {
                sort: fixture.u,
                ordinal: 0
            },
            ExactValue::Uninterpreted {
                sort: fixture.u,
                ordinal: 1
            }
        ]
    );
    assert_eq!(evaluation.visited_assignments, 2);
}

#[test]
fn shadowing_uses_inner_value_and_restores_outer_value_afterward() {
    let fixture = Fixture::new();
    let snapshot = fixture.capture(|builder| {
        let outer = builder.bound(&[fixture.u], 0).unwrap();
        let inner = builder.bound(&[fixture.u, fixture.u], 0).unwrap();
        let inner_p = predicate(builder, fixture.p, fixture.seed.bool_sort(), &[inner]);
        let exists = quantify(
            builder,
            &[fixture.u],
            OriginalKind::Exists,
            &[fixture.u],
            inner_p,
        );
        let outer_p = predicate(builder, fixture.p, fixture.seed.bool_sort(), &[outer]);
        let body = op(
            builder,
            Operator::And,
            fixture.seed.bool_sort(),
            &[exists, outer_p],
        );
        quantify(builder, &[], OriginalKind::Forall, &[fixture.u], body)
    });
    let candidate = fixture.candidate(
        &snapshot,
        &Tables {
            p: [false, true],
            ..Tables::default()
        },
    );
    let (root, evaluation) = false_result(run(&snapshot, &candidate));
    let witness = &evaluation.witnesses[root.witness.unwrap().0];
    assert_eq!(
        assigned(&candidate, witness),
        vec![ExactValue::Uninterpreted {
            sort: fixture.u,
            ordinal: 0
        }]
    );
    assert!(evaluation.witnesses.iter().any(|witness| witness.kind
        == WitnessKind::TrueExistential
        && assigned(&candidate, witness)
            == vec![ExactValue::Uninterpreted {
                sort: fixture.u,
                ordinal: 1
            }]));
}

#[test]
fn forall_exists_differs_from_exists_forall_on_the_same_matrix() {
    let fixture = Fixture::new();
    let forward = alternation_formula(&fixture, true);
    let reverse = alternation_formula(&fixture, false);
    assert!(truth(&run(
        &forward,
        &fixture.candidate(&forward, &Tables::default())
    )));
    let candidate = fixture.candidate(&reverse, &Tables::default());
    let (root, evaluation) = false_result(run(&reverse, &candidate));
    let witness = &evaluation.witnesses[root.witness.unwrap().0];
    let WitnessKind::ExhaustedExistential {
        assignments,
        counterexample,
    } = &witness.kind
    else {
        panic!("expected exhausted existential")
    };
    assert_eq!(*assignments, 2);
    let nested = evaluation.witness(counterexample.unwrap());
    assert_eq!(nested.kind, WitnessKind::FalseUniversal);
    assert_eq!(witness.assignment.as_ref(), nested.environment.as_ref());
    assert_eq!(
        assigned(&candidate, witness),
        vec![ExactValue::Uninterpreted {
            sort: fixture.u,
            ordinal: 1
        }]
    );
    assert_eq!(
        evaluation
            .witnesses
            .iter()
            .filter(|witness| witness.kind == WitnessKind::FalseUniversal)
            .count(),
        2
    );
}

#[test]
fn connective_findings_select_the_truth_relevant_child() {
    let fixture = Fixture::new();
    for (operator, expected, expected_kind) in [
        (Operator::And, false, WitnessKind::FalseUniversal),
        (Operator::Or, true, WitnessKind::TrueExistential),
        (Operator::Implies, false, WitnessKind::FalseUniversal),
    ] {
        for reverse in [false, true] {
            let snapshot = fixture.capture(|builder| {
                let boolean = fixture.seed.bool_sort();
                let b = builder.bound(&[boolean], 0).unwrap();
                let yes = quantify(builder, &[], OriginalKind::Exists, &[boolean], b);
                let no = quantify(builder, &[], OriginalKind::Forall, &[boolean], b);
                let arguments = if reverse && operator != Operator::Implies {
                    [no, yes]
                } else {
                    [yes, no]
                };
                op(builder, operator, boolean, &arguments)
            });
            let candidate = fixture.candidate(&snapshot, &Tables::default());
            let outcome = run(&snapshot, &candidate);
            assert_eq!(truth(&outcome), expected);
            let evaluation = match outcome {
                EvaluationOutcome::Satisfied(evaluation)
                | EvaluationOutcome::False { evaluation, .. } => evaluation,
                _ => unreachable!(),
            };
            assert_eq!(
                evaluation
                    .witness(evaluation.roots[0].witness.unwrap())
                    .kind,
                expected_kind
            );
        }
    }
}

#[test]
fn true_implication_keeps_the_false_antecedent_finding() {
    let fixture = Fixture::new();
    let snapshot = fixture.capture(|builder| {
        let boolean = fixture.seed.bool_sort();
        let b = builder.bound(&[boolean], 0).unwrap();
        let no = quantify(builder, &[], OriginalKind::Forall, &[boolean], b);
        let yes = quantify(builder, &[], OriginalKind::Exists, &[boolean], b);
        op(builder, Operator::Implies, boolean, &[no, yes])
    });
    let candidate = fixture.candidate(&snapshot, &Tables::default());
    let EvaluationOutcome::Satisfied(evaluation) = run(&snapshot, &candidate) else {
        panic!("expected true implication")
    };
    assert_eq!(
        evaluation
            .witness(evaluation.roots[0].witness.unwrap())
            .kind,
        WitnessKind::FalseUniversal
    );
}

#[test]
fn exhausted_existential_retains_one_representative_assignment() {
    let fixture = Fixture::new();
    let snapshot = fixture.capture(|builder| {
        let boolean = fixture.seed.bool_sort();
        let no = op(builder, Operator::BoolConst(false), boolean, &[]);
        quantify(builder, &[], OriginalKind::Exists, &[boolean; 12], no)
    });
    let candidate = fixture.candidate(&snapshot, &Tables::default());
    let (root, evaluation) = false_result(run(&snapshot, &candidate));
    assert_eq!(evaluation.visited_assignments, 4096);
    assert_eq!(evaluation.witnesses.len(), 1);
    let witness = evaluation.witness(root.witness.unwrap());
    assert_eq!(
        witness.kind,
        WitnessKind::ExhaustedExistential {
            assignments: 4096,
            counterexample: None
        }
    );
    assert_eq!(
        assigned(&candidate, witness),
        vec![ExactValue::Bool(true); 12]
    );
}

#[test]
fn connective_skips_uninformative_children_of_relevant_truth() {
    let fixture = Fixture::new();
    for (operator, constant, kind, expected_kind) in [
        (
            Operator::And,
            false,
            OriginalKind::Forall,
            WitnessKind::FalseUniversal,
        ),
        (
            Operator::And,
            true,
            OriginalKind::Exists,
            WitnessKind::TrueExistential,
        ),
        (
            Operator::Or,
            false,
            OriginalKind::Forall,
            WitnessKind::FalseUniversal,
        ),
        (
            Operator::Or,
            true,
            OriginalKind::Exists,
            WitnessKind::TrueExistential,
        ),
    ] {
        let snapshot = fixture.capture(|builder| {
            let boolean = fixture.seed.bool_sort();
            let constant = op(builder, Operator::BoolConst(constant), boolean, &[]);
            let b = builder.bound(&[boolean], 0).unwrap();
            let quantifier = quantify(builder, &[], kind, &[boolean], b);
            op(builder, operator, boolean, &[constant, quantifier])
        });
        let candidate = fixture.candidate(&snapshot, &Tables::default());
        let outcome = run(&snapshot, &candidate);
        assert_eq!(truth(&outcome), constant);
        let evaluation = match outcome {
            EvaluationOutcome::Satisfied(evaluation)
            | EvaluationOutcome::False { evaluation, .. } => evaluation,
            _ => unreachable!(),
        };
        assert_eq!(
            evaluation
                .witness(evaluation.roots[0].witness.unwrap())
                .kind,
            expected_kind
        );
    }
}

#[test]
fn boolean_binder_uses_false_and_true_and_keeps_typed_witness() {
    let fixture = Fixture::new();
    let snapshot = fixture.capture(|builder| {
        let boolean = fixture.seed.bool_sort();
        let b = builder.bound(&[boolean], 0).unwrap();
        quantify(builder, &[], OriginalKind::Exists, &[boolean], b)
    });
    let candidate = fixture.candidate(&snapshot, &Tables::default());
    let EvaluationOutcome::Satisfied(evaluation) = run(&snapshot, &candidate) else {
        panic!("expected true existential")
    };
    let root = evaluation.roots[0];
    let witness = &evaluation.witnesses[root.witness.unwrap().0];
    assert_eq!(witness.kind, WitnessKind::TrueExistential);
    assert_eq!(assigned(&candidate, witness), vec![ExactValue::Bool(true)]);
    assert_eq!(evaluation.visited_assignments, 2);
}

#[test]
fn observed_universe_never_produces_a_verdict() {
    partial(
        DomainCoverage::Observed,
        CertifierIncomplete::ObservedDomains,
    );
}

#[test]
fn unresolved_nonfinite_universe_never_produces_a_verdict() {
    partial(
        DomainCoverage::UnresolvedNonFinite,
        CertifierIncomplete::UnresolvedNonFiniteDomains,
    );
}

fn partial(coverage: DomainCoverage, reason: CertifierIncomplete) {
    let fixture = Fixture::new();
    let snapshot = alternation_formula(&fixture, true);
    let candidate = CandidateEnvelope::new(
        fixture.builder(&snapshot, &Tables::default()).finish(),
        coverage,
    );
    assert_eq!(
        run(&snapshot, &candidate),
        EvaluationOutcome::Unresolved(reason)
    );
}

#[test]
fn mixed_sort_binder_order_uses_the_correct_argument_sort() {
    let fixture = Fixture::new();
    let snapshot = fixture.capture(|builder| {
        let x = builder.bound(&[fixture.u, fixture.v], 1).unwrap();
        let y = builder.bound(&[fixture.u, fixture.v], 0).unwrap();
        let body = predicate(builder, fixture.mixed, fixture.seed.bool_sort(), &[x, y]);
        quantify(
            builder,
            &[],
            OriginalKind::Exists,
            &[fixture.u, fixture.v],
            body,
        )
    });
    let candidate = fixture.candidate(&snapshot, &Tables::default());
    let EvaluationOutcome::Satisfied(evaluation) = run(&snapshot, &candidate) else {
        panic!("expected mixed witness")
    };
    let witness = &evaluation.witnesses[evaluation.roots[0].witness.unwrap().0];
    assert_eq!(
        assigned(&candidate, witness),
        vec![
            ExactValue::Uninterpreted {
                sort: fixture.u,
                ordinal: 1
            },
            ExactValue::Uninterpreted {
                sort: fixture.v,
                ordinal: 0
            }
        ]
    );
}

#[test]
fn refinement_rechecks_all_originals_with_a_fresh_candidate_cache() {
    let fixture = Fixture::new();
    let mut builder = QuantifiedFixtureBuilder::new(&fixture.seed).unwrap();
    let x = builder.bound(&[fixture.u], 0).unwrap();
    let p = predicate(&mut builder, fixture.p, fixture.seed.bool_sort(), &[x]);
    let all_p = quantify(&mut builder, &[], OriginalKind::Forall, &[fixture.u], p);
    let no_p = op(&mut builder, Operator::Not, fixture.seed.bool_sort(), &[p]);
    let all_no_p = quantify(&mut builder, &[], OriginalKind::Forall, &[fixture.u], no_p);
    builder
        .assertion(fixture.seed.assertions()[0].id, all_p)
        .unwrap();
    builder
        .assertion(fixture.seed.assertions()[1].id, all_no_p)
        .unwrap();
    let snapshot = builder.finish(&control()).unwrap();
    let first = fixture.candidate(&snapshot, &Tables::default());
    let replacement = fixture.candidate(
        &snapshot,
        &Tables {
            p: [true, true],
            ..Tables::default()
        },
    );
    let (first_root, _) = false_result(run(&snapshot, &first));
    let (next_root, _) = false_result(run(&snapshot, &replacement));
    assert_eq!(
        first_root.occurrence,
        InputOccurrence::Assertion(snapshot.assertions()[0].id)
    );
    assert_eq!(
        next_root.occurrence,
        InputOccurrence::Assertion(snapshot.assertions()[1].id)
    );
    let single = finite_formula(&fixture, true);
    let valid = fixture.candidate(
        &single,
        &Tables {
            f: [0, 0],
            ..Tables::default()
        },
    );
    assert!(truth(&run(&single, &valid)));
}

#[test]
fn second_repeated_assumption_keeps_its_ordinal() {
    let fixture = Fixture::new();
    let mut builder = QuantifiedFixtureBuilder::new(&fixture.seed).unwrap();
    let boolean = fixture.seed.bool_sort();
    let b = builder.bound(&[boolean], 0).unwrap();
    let root = quantify(&mut builder, &[], OriginalKind::Forall, &[boolean], b);
    builder.assumption(1, root, root, false).unwrap();
    let snapshot = builder.finish(&control()).unwrap();
    let candidate = fixture.candidate(&snapshot, &Tables::default());
    let (root, evaluation) = false_result(run(&snapshot, &candidate));
    assert_eq!(root.occurrence, InputOccurrence::Assumption(1));
    assert_eq!(evaluation.roots.len(), 4);
}

#[test]
fn negative_assumption_evaluates_its_captured_root_once() {
    let fixture = Fixture::new();
    let mut builder = QuantifiedFixtureBuilder::new(&fixture.seed).unwrap();
    let boolean = fixture.seed.bool_sort();
    let b = builder.bound(&[boolean], 0).unwrap();
    let atom = quantify(&mut builder, &[], OriginalKind::Exists, &[boolean], b);
    let root = op(&mut builder, Operator::Not, boolean, &[atom]);
    builder.assumption(0, root, atom, true).unwrap();
    let snapshot = builder.finish(&control()).unwrap();
    let candidate = fixture.candidate(&snapshot, &Tables::default());
    let (root, evaluation) = false_result(run(&snapshot, &candidate));
    assert_eq!(root.occurrence, InputOccurrence::Assumption(0));
    assert_eq!(
        evaluation.witnesses[root.witness.unwrap().0].kind,
        WitnessKind::TrueExistential
    );
}

#[test]
fn assignment_budget_counts_visited_tuples_and_permits_exact_limit() {
    let fixture = Fixture::new();
    let snapshot = fixture.capture(|builder| {
        let boolean = fixture.seed.bool_sort();
        let b = builder.bound(&[boolean], 0).unwrap();
        quantify(builder, &[], OriginalKind::Exists, &[boolean], b)
    });
    let candidate = fixture.candidate(&snapshot, &Tables::default());
    for limit in [0, 1] {
        assert_eq!(
            evaluate_finite(
                &snapshot,
                &candidate,
                &control(),
                EvaluationBudget {
                    assignments: limit,
                    nodes: usize::MAX
                }
            ),
            Err(EvaluationFailure::Stopped(StopReason::ResourceExhausted(
                ResourceKind::Steps
            )))
        );
    }
    let result = evaluate_finite(
        &snapshot,
        &candidate,
        &control(),
        EvaluationBudget {
            assignments: 2,
            nodes: usize::MAX,
        },
    )
    .unwrap();
    assert!(truth(&result));
}

#[test]
fn large_product_is_lazy_and_can_stop_after_one_witness() {
    let fixture = Fixture::new();
    let snapshot = fixture.capture(|builder| {
        let boolean = fixture.seed.bool_sort();
        let yes = op(builder, Operator::BoolConst(true), boolean, &[]);
        quantify(
            builder,
            &[],
            OriginalKind::Exists,
            &vec![boolean; usize::BITS as usize - 2],
            yes,
        )
    });
    let candidate = fixture.candidate(&snapshot, &Tables::default());
    let EvaluationOutcome::Satisfied(evaluation) = evaluate_finite(
        &snapshot,
        &candidate,
        &control(),
        EvaluationBudget {
            assignments: 1,
            nodes: 100,
        },
    )
    .unwrap() else {
        panic!("expected immediate witness")
    };
    assert_eq!(evaluation.visited_assignments, 1);
}

fn long_product(fixture: &Fixture) -> QuerySnapshot {
    fixture.capture(|builder| {
        let boolean = fixture.seed.bool_sort();
        let b = builder.bound(&vec![boolean; 12], 0).unwrap();
        let body = op(builder, Operator::Equal, boolean, &[b, b]);
        quantify(builder, &[], OriginalKind::Forall, &vec![boolean; 12], body)
    })
}

fn middle_stop(reason: StopReason) {
    let fixture = Fixture::new();
    let snapshot = long_product(&fixture);
    let candidate = fixture.candidate(&snapshot, &Tables::default());
    let token = CancellationToken::new();
    let calls = Rc::new(Cell::new(0));
    let limits = CheckLimits {
        cancellation: Some(token.clone()),
        timeout: Some(Duration::from_nanos(1)),
    };
    let clock = CheckControl::with_test_clock(&limits, {
        let calls = Rc::clone(&calls);
        move || {
            calls.set(calls.get() + 1);
            if calls.get() > 100 {
                if reason == StopReason::Cancelled {
                    token.cancel();
                }
                if reason == StopReason::TimedOut {
                    return Duration::from_nanos(1);
                }
            }
            Duration::ZERO
        }
    });
    assert_eq!(
        evaluate_finite(&snapshot, &candidate, &clock, EvaluationBudget::default()),
        Err(EvaluationFailure::Stopped(reason))
    );
    assert!(calls.get() > 100);
    assert!(truth(&run(&snapshot, &candidate)));
}

#[test]
fn cancellation_mid_product_preserves_the_reason_and_no_verdict() {
    middle_stop(StopReason::Cancelled);
}

#[test]
fn timeout_mid_product_preserves_the_reason_and_no_verdict() {
    middle_stop(StopReason::TimedOut);
}

#[test]
fn preexisting_stop_precedes_budget_and_partial_coverage() {
    let fixture = Fixture::new();
    let candidate = CandidateEnvelope::new(
        fixture.builder(&fixture.seed, &Tables::default()).finish(),
        DomainCoverage::Observed,
    );
    let token = CancellationToken::new();
    token.cancel();
    let stopped = CheckControl::new(&CheckLimits {
        cancellation: Some(token),
        ..CheckLimits::default()
    });
    assert_eq!(
        evaluate_finite(
            &fixture.seed,
            &candidate,
            &stopped,
            EvaluationBudget {
                assignments: 0,
                nodes: 0
            }
        ),
        Err(EvaluationFailure::Stopped(StopReason::Cancelled))
    );
}

#[test]
fn deep_formula_uses_an_explicit_stack_and_a_node_budget() {
    std::thread::Builder::new()
        .stack_size(128 * 1024)
        .spawn(|| {
            let fixture = Fixture::new();
            let snapshot = fixture.capture(|builder| {
                let boolean = fixture.seed.bool_sort();
                let b = builder.bound(&[boolean], 0).unwrap();
                let mut body = quantify(builder, &[], OriginalKind::Exists, &[boolean], b);
                for _ in 0..10_000 {
                    body = op(builder, Operator::Not, boolean, &[body]);
                }
                body
            });
            let candidate = fixture.candidate(&snapshot, &Tables::default());
            let started = Instant::now();
            let result = run(&snapshot, &candidate);
            let elapsed = started.elapsed();
            assert!(truth(&result));
            eprintln!("10000-deep evaluation: {} ms", elapsed.as_millis());
            assert_eq!(
                evaluate_finite(
                    &snapshot,
                    &candidate,
                    &control(),
                    EvaluationBudget {
                        assignments: usize::MAX,
                        nodes: 100
                    }
                ),
                Err(EvaluationFailure::Stopped(StopReason::ResourceExhausted(
                    ResourceKind::Steps
                )))
            );
        })
        .unwrap()
        .join()
        .unwrap();
}

#[test]
fn foreign_capture_refuses_before_partial_coverage() {
    let fixture = Fixture::new();
    let snapshot = finite_formula(&fixture, false);
    let foreign = finite_formula(&fixture, false);
    let candidate = CandidateEnvelope::new(
        fixture.builder(&snapshot, &Tables::default()).finish(),
        DomainCoverage::Observed,
    );
    assert_eq!(
        evaluate_finite(
            &foreign,
            &candidate,
            &control(),
            EvaluationBudget::default()
        ),
        Err(EvaluationFailure::Lookup(OriginalLookupError::WrongCapture))
    );
}

#[test]
fn ground_reconstruction_is_checked_before_quantified_truth() {
    let mut session = Session::new();
    let yes = session.bool_const(true).unwrap();
    let id = session.assert(yes, None).unwrap();
    let seed = session.prepare_query(&[], CheckLimits::default()).unwrap();
    let mut original = QuantifiedFixtureBuilder::new(&seed).unwrap();
    let boolean = seed.bool_sort();
    let b = original.bound(&[boolean], 0).unwrap();
    let exists = quantify(&mut original, &[], OriginalKind::Exists, &[boolean], b);
    original.assertion(id, exists).unwrap();
    let snapshot = original.finish(&control()).unwrap();
    let mut builder = CandidateBuilder::new(&snapshot).unwrap();
    let no = builder.value(ExactValue::Bool(false));
    builder.value(ExactValue::Bool(true));
    builder.reconstructed_term(snapshot.term_table().find(yes).unwrap(), no);
    let candidate = CandidateEnvelope::finite(builder.finish());
    assert_eq!(
        evaluate_finite(
            &snapshot,
            &candidate,
            &control(),
            EvaluationBudget::default()
        ),
        Err(EvaluationFailure::Rejected(CandidateError::Ground(
            qf_uf::CandidateError::InconsistentTermValue(yes)
        )))
    );
}

#[test]
fn captured_original_replaces_seed_assertion_semantics() {
    let mut session = Session::new();
    let no = session.bool_const(false).unwrap();
    let id = session.assert(no, None).unwrap();
    let seed = session.prepare_query(&[], CheckLimits::default()).unwrap();
    let mut original = QuantifiedFixtureBuilder::new(&seed).unwrap();
    let boolean = seed.bool_sort();
    let b = original.bound(&[boolean], 0).unwrap();
    let exists = quantify(&mut original, &[], OriginalKind::Exists, &[boolean], b);
    original.assertion(id, exists).unwrap();
    let snapshot = original.finish(&control()).unwrap();
    let mut builder = CandidateBuilder::new(&snapshot).unwrap();
    let false_value = builder.value(ExactValue::Bool(false));
    builder.value(ExactValue::Bool(true));
    builder.reconstructed_term(snapshot.term_table().find(no).unwrap(), false_value);
    let candidate = CandidateEnvelope::finite(builder.finish());
    assert!(truth(&run(&snapshot, &candidate)));
}

#[test]
fn false_ground_original_keeps_its_occurrence_without_quantifier_witness() {
    let mut session = Session::new();
    let yes = session.bool_const(true).unwrap();
    let no = session.bool_const(false).unwrap();
    session.assert(yes, None).unwrap();
    let false_id = session.assert(no, None).unwrap();
    let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
    let mut builder = CandidateBuilder::new(&snapshot).unwrap();
    let false_value = builder.value(ExactValue::Bool(false));
    let true_value = builder.value(ExactValue::Bool(true));
    builder.reconstructed_term(snapshot.term_table().find(yes).unwrap(), true_value);
    builder.reconstructed_term(snapshot.term_table().find(no).unwrap(), false_value);
    let candidate = CandidateEnvelope::finite(builder.finish());
    let (root, evaluation) = false_result(run(&snapshot, &candidate));
    assert_eq!(root.occurrence, InputOccurrence::Assertion(false_id));
    assert_eq!(root.root, OriginalFormulaRef::Ground(no));
    assert_eq!(root.witness, None);
    assert_eq!(root.source, None);
    assert!(evaluation.witnesses.is_empty());
}

#[test]
fn repeated_closed_original_reuses_only_its_exact_environment() {
    let fixture = Fixture::new();
    let mut builder = QuantifiedFixtureBuilder::new(&fixture.seed).unwrap();
    let boolean = fixture.seed.bool_sort();
    let b = builder.bound(&[boolean], 0).unwrap();
    let root = quantify(&mut builder, &[], OriginalKind::Exists, &[boolean], b);
    for assertion in fixture.seed.assertions() {
        builder.assertion(assertion.id, root).unwrap();
    }
    let snapshot = builder.finish(&control()).unwrap();
    let candidate = fixture.candidate(&snapshot, &Tables::default());
    let EvaluationOutcome::Satisfied(evaluation) = evaluate_finite(
        &snapshot,
        &candidate,
        &control(),
        EvaluationBudget {
            assignments: 2,
            nodes: usize::MAX,
        },
    )
    .unwrap() else {
        panic!("expected repeated true originals")
    };
    assert_eq!(evaluation.visited_assignments, 2);
    assert_eq!(evaluation.roots[0].witness, evaluation.roots[1].witness);
    assert_ne!(evaluation.roots[0].source, evaluation.roots[1].source);
}

#[test]
fn boolean_operator_truth_tables_match_independent_expected_values() {
    let fixture = Fixture::new();
    for operator in [
        Operator::BoolConst(false),
        Operator::BoolConst(true),
        Operator::Equal,
        Operator::Distinct,
        Operator::Not,
        Operator::And,
        Operator::Or,
        Operator::Implies,
        Operator::Xor,
        Operator::Ite,
    ] {
        let arity = match operator {
            Operator::BoolConst(_) => 0,
            Operator::Not => 1,
            Operator::Ite => 3,
            _ => 2,
        };
        for bits in 0..1usize << arity {
            let inputs = (0..arity)
                .map(|position| bits & (1 << position) != 0)
                .collect::<Vec<_>>();
            let expected = match operator {
                Operator::BoolConst(value) => value,
                Operator::Equal => inputs[0] == inputs[1],
                Operator::Distinct | Operator::Xor => inputs[0] != inputs[1],
                Operator::Not => !inputs[0],
                Operator::And => inputs.iter().all(|&value| value),
                Operator::Or => inputs.iter().any(|&value| value),
                Operator::Implies => bits != 1,
                Operator::Ite => inputs[usize::from(!inputs[0]) + 1],
                _ => unreachable!(),
            };
            let snapshot = fixture.capture(|builder| {
                let boolean = fixture.seed.bool_sort();
                let arguments = inputs
                    .iter()
                    .map(|&value| op(builder, Operator::BoolConst(value), boolean, &[]))
                    .collect::<Vec<_>>();
                op(builder, operator, boolean, &arguments)
            });
            let candidate = fixture.candidate(&snapshot, &Tables::default());
            assert_eq!(
                truth(&run(&snapshot, &candidate)),
                expected,
                "{operator:?}, {inputs:?}"
            );
        }
    }
}

#[test]
fn variadic_boolean_and_distinct_operators_visit_late_arguments() {
    let fixture = Fixture::new();
    for (operator, inputs, expected) in [
        (Operator::And, [true, true, false], false),
        (Operator::Or, [false, false, true], true),
        (Operator::Distinct, [true, false, true], false),
    ] {
        let snapshot = fixture.capture(|builder| {
            let boolean = fixture.seed.bool_sort();
            let arguments =
                inputs.map(|value| op(builder, Operator::BoolConst(value), boolean, &[]));
            op(builder, operator, boolean, &arguments)
        });
        let candidate = fixture.candidate(&snapshot, &Tables::default());
        assert_eq!(truth(&run(&snapshot, &candidate)), expected);
    }
}

#[test]
fn ite_selects_the_value_and_witness_of_its_selected_branch() {
    let fixture = Fixture::new();
    for condition in [false, true] {
        let snapshot = fixture.capture(|builder| {
            let boolean = fixture.seed.bool_sort();
            let condition = op(builder, Operator::BoolConst(condition), boolean, &[]);
            let b = builder.bound(&[boolean], 0).unwrap();
            let yes = quantify(builder, &[], OriginalKind::Exists, &[boolean], b);
            let no = quantify(builder, &[], OriginalKind::Forall, &[boolean], b);
            op(builder, Operator::Ite, boolean, &[condition, yes, no])
        });
        let candidate = fixture.candidate(&snapshot, &Tables::default());
        let outcome = run(&snapshot, &candidate);
        assert_eq!(truth(&outcome), condition);
        let evaluation = match outcome {
            EvaluationOutcome::Satisfied(evaluation)
            | EvaluationOutcome::False { evaluation, .. } => evaluation,
            _ => unreachable!(),
        };
        let witness = &evaluation.witnesses[evaluation.roots[0].witness.unwrap().0];
        assert_eq!(
            witness.kind,
            if condition {
                WitnessKind::TrueExistential
            } else {
                WitnessKind::FalseUniversal
            }
        );
    }
}

#[test]
fn sparse_function_defaults_are_used_for_unobserved_bound_arguments() {
    let fixture = Fixture::new();
    let snapshot = fixture.capture(|builder| {
        let x = builder.bound(&[fixture.u], 0).unwrap();
        let body = predicate(builder, fixture.guard, fixture.seed.bool_sort(), &[]);
        let px = predicate(builder, fixture.p, fixture.seed.bool_sort(), &[x]);
        let body = op(
            builder,
            Operator::And,
            fixture.seed.bool_sort(),
            &[body, px],
        );
        quantify(builder, &[], OriginalKind::Forall, &[fixture.u], body)
    });
    let mut builder = CandidateBuilder::new(&snapshot).unwrap();
    let no = builder.value(ExactValue::Bool(false));
    let yes = builder.value(ExactValue::Bool(true));
    let u0 = builder.value(ExactValue::Uninterpreted {
        sort: fixture.u,
        ordinal: 0,
    });
    let u1 = builder.value(ExactValue::Uninterpreted {
        sort: fixture.u,
        ordinal: 1,
    });
    let v0 = builder.value(ExactValue::Uninterpreted {
        sort: fixture.v,
        ordinal: 0,
    });
    builder.domain(fixture.u, vec![u0, u1]);
    builder.domain(fixture.v, vec![v0]);
    builder.interpretation(fixture.p, Some(yes), vec![FunctionRow::new(vec![u0], yes)]);
    builder.interpretation(fixture.f, Some(u0), vec![]);
    builder.interpretation(fixture.q, Some(no), vec![]);
    builder.interpretation(fixture.mixed, Some(no), vec![]);
    builder.interpretation(fixture.guard, Some(yes), vec![]);
    for id in 0..snapshot.term_table().query_len() as u32 {
        builder.reconstructed_term(id, yes);
    }
    let candidate = CandidateEnvelope::finite(builder.finish());
    assert!(truth(&run(&snapshot, &candidate)));
}

#[test]
fn environment_indices_are_innermost_and_shared_prefixes_are_interned() {
    let fixture = Fixture::new();
    let candidate = fixture.candidate(&fixture.seed, &Tables::default());
    let values = &candidate.candidate().domains()[0].members;
    let mut environments = Environments::default();
    let outer = environments.extend(EnvironmentId(0), &[values[0]]);
    let inner = environments.extend(outer, &[values[1]]);
    assert_eq!(environments.bound(inner, 0).unwrap(), values[1]);
    assert_eq!(environments.bound(inner, 1).unwrap(), values[0]);
    assert_eq!(environments.bound(outer, 0).unwrap(), values[0]);
    assert_eq!(environments.values(inner).as_ref(), values.as_ref());
    assert_eq!(environments.extend(EnvironmentId(0), values), inner);
    assert_eq!(
        environments.bound(inner, 2),
        Err(EvaluationFailure::Refused(EvaluationRefusal::UnboundIndex(
            2
        )))
    );
    assert_eq!(
        environments.bound(EnvironmentId(0), 0),
        Err(EvaluationFailure::Refused(EvaluationRefusal::UnboundIndex(
            0
        )))
    );
}

#[test]
fn shared_open_quantifier_reuses_its_identical_environment() {
    let fixture = Fixture::new();
    let snapshot = fixture.capture(|builder| {
        let boolean = fixture.seed.bool_sort();
        let b = builder.bound(&[fixture.u, boolean], 0).unwrap();
        let exists = quantify(builder, &[fixture.u], OriginalKind::Exists, &[boolean], b);
        let repeated = op(builder, Operator::And, boolean, &[exists, exists]);
        quantify(builder, &[], OriginalKind::Forall, &[fixture.u], repeated)
    });
    let candidate = fixture.candidate(&snapshot, &Tables::default());
    let EvaluationOutcome::Satisfied(evaluation) = evaluate_finite(
        &snapshot,
        &candidate,
        &control(),
        EvaluationBudget {
            assignments: 6,
            nodes: usize::MAX,
        },
    )
    .unwrap() else {
        panic!("expected shared open formula")
    };
    assert_eq!(evaluation.visited_assignments, 6);
}

#[test]
fn nested_false_universals_keep_environments_and_body_findings() {
    let fixture = Fixture::new();
    let snapshot = shadowing_formula(&fixture);
    let candidate = fixture.candidate(&snapshot, &Tables::default());
    let (root, evaluation) = false_result(run(&snapshot, &candidate));
    let outer = evaluation.witness(root.witness.unwrap());
    let middle = evaluation.witness(outer.body.unwrap());
    let inner = evaluation.witness(middle.body.unwrap());
    let u0 = candidate.candidate().domains()[0].members[0];
    assert_eq!(outer.kind, WitnessKind::FalseUniversal);
    assert_eq!(middle.kind, WitnessKind::FalseUniversal);
    assert_eq!(inner.kind, WitnessKind::FalseUniversal);
    assert!(outer.environment.is_empty());
    assert_eq!(middle.environment.as_ref(), &[u0]);
    assert_eq!(inner.environment.as_ref(), &[u0, u0]);
    assert_eq!(
        assigned(&candidate, inner),
        vec![ExactValue::Uninterpreted {
            sort: fixture.u,
            ordinal: 1
        }]
    );
    for witness in [outer, middle, inner] {
        assert_eq!(
            snapshot
                .original_view()
                .unwrap()
                .node(witness.node)
                .unwrap()
                .kind,
            OriginalKind::Forall
        );
    }
}

#[test]
fn application_argument_order_is_preserved_on_an_asymmetric_matrix() {
    let fixture = Fixture::new();
    let snapshot = fixture.capture(|builder| {
        let x = builder.bound(&[fixture.u, fixture.u], 1).unwrap();
        let y = builder.bound(&[fixture.u, fixture.u], 0).unwrap();
        let body = predicate(builder, fixture.q, fixture.seed.bool_sort(), &[x, y]);
        quantify(
            builder,
            &[],
            OriginalKind::Exists,
            &[fixture.u, fixture.u],
            body,
        )
    });
    let candidate = fixture.candidate(
        &snapshot,
        &Tables {
            q: [[false, true], [false, false]],
            ..Tables::default()
        },
    );
    let EvaluationOutcome::Satisfied(evaluation) = run(&snapshot, &candidate) else {
        panic!("expected asymmetric witness")
    };
    assert_eq!(
        assigned(
            &candidate,
            evaluation.witness(evaluation.roots[0].witness.unwrap())
        ),
        vec![
            ExactValue::Uninterpreted {
                sort: fixture.u,
                ordinal: 0
            },
            ExactValue::Uninterpreted {
                sort: fixture.u,
                ordinal: 1
            }
        ]
    );
}

#[test]
fn initial_stop_precedes_foreign_capture_lookup() {
    let fixture = Fixture::new();
    let snapshot = finite_formula(&fixture, false);
    let foreign = finite_formula(&fixture, false);
    let candidate = fixture.candidate(&snapshot, &Tables::default());
    let token = CancellationToken::new();
    token.cancel();
    let stopped = CheckControl::new(&CheckLimits {
        cancellation: Some(token),
        ..CheckLimits::default()
    });
    assert_eq!(
        evaluate_finite(&foreign, &candidate, &stopped, EvaluationBudget::default()),
        Err(EvaluationFailure::Stopped(StopReason::Cancelled))
    );
}

#[test]
fn error_conversions_keep_rejection_lookup_and_stop_reasons() {
    let rejected = CandidateError::Ground(qf_uf::CandidateError::WrongCapture);
    assert_eq!(
        EvaluationFailure::from(CertifierFailure::Rejected(rejected)),
        EvaluationFailure::Rejected(rejected)
    );
    assert_eq!(
        EvaluationFailure::from(CertifierFailure::Stopped(StopReason::TimedOut)),
        EvaluationFailure::Stopped(StopReason::TimedOut)
    );
    assert_eq!(
        EvaluationFailure::from(qf_uf::CandidateError::WrongCapture),
        EvaluationFailure::Rejected(rejected)
    );
    assert_eq!(
        EvaluationFailure::from(OriginalLookupError::StaleScope),
        EvaluationFailure::Lookup(OriginalLookupError::StaleScope)
    );
}

#[test]
fn assignment_counter_cannot_overflow_at_the_limit() {
    let mut visited = usize::MAX - 1;
    Evaluator::spend(&mut visited, usize::MAX).unwrap();
    assert_eq!(visited, usize::MAX);
    assert_eq!(
        Evaluator::spend(&mut visited, usize::MAX),
        Err(EvaluationFailure::Stopped(StopReason::ResourceExhausted(
            ResourceKind::Steps
        )))
    );
}

#[test]
fn universal_checks_a_domain_member_absent_from_ground_terms() {
    let mut session = Session::new();
    let u = session.declare_sort("U").unwrap();
    let a = session.declare("a", &[], u).unwrap();
    let p = session.declare("p", &[u], session.bool_sort()).unwrap();
    let a_term = session.apply(a, &[]).unwrap();
    let pa = session.apply(p, &[a_term]).unwrap();
    let assertion = session.assert(pa, None).unwrap();
    let seed = session.prepare_query(&[], CheckLimits::default()).unwrap();
    let mut originals = QuantifiedFixtureBuilder::new(&seed).unwrap();
    let x = originals.bound(&[u], 0).unwrap();
    let px = predicate(&mut originals, p, seed.bool_sort(), &[x]);
    let all_p = quantify(&mut originals, &[], OriginalKind::Forall, &[u], px);
    originals.assertion(assertion, all_p).unwrap();
    let snapshot = originals.finish(&control()).unwrap();
    let mut builder = CandidateBuilder::new(&snapshot).unwrap();
    let no = builder.value(ExactValue::Bool(false));
    let yes = builder.value(ExactValue::Bool(true));
    let u0 = builder.value(ExactValue::Uninterpreted {
        sort: u,
        ordinal: 0,
    });
    let u1 = builder.value(ExactValue::Uninterpreted {
        sort: u,
        ordinal: 1,
    });
    builder.domain(u, vec![u0, u1]);
    builder.interpretation(a, Some(u0), vec![]);
    builder.interpretation(p, Some(no), vec![FunctionRow::new(vec![u0], yes)]);
    builder.reconstructed_term(snapshot.term_table().find(a_term).unwrap(), u0);
    builder.reconstructed_term(snapshot.term_table().find(pa).unwrap(), yes);
    let candidate = CandidateEnvelope::finite(builder.finish());
    let (root, evaluation) = false_result(run(&snapshot, &candidate));
    assert_eq!(root.occurrence, InputOccurrence::Assertion(assertion));
    assert_eq!(
        assigned(&candidate, evaluation.witness(root.witness.unwrap())),
        vec![ExactValue::Uninterpreted {
            sort: u,
            ordinal: 1
        }]
    );
    assert_eq!(evaluation.visited_assignments, 2);
}

#[test]
fn ite_can_select_uninterpreted_values_under_bound_conditions() {
    let fixture = Fixture::new();
    let snapshot = fixture.capture(|builder| {
        let boolean = fixture.seed.bool_sort();
        let environment = [boolean, fixture.u, fixture.u];
        let condition = builder.bound(&environment, 2).unwrap();
        let x = builder.bound(&environment, 1).unwrap();
        let y = builder.bound(&environment, 0).unwrap();
        let chosen = builder
            .ground(Operator::Ite, fixture.u, &[condition, x, y])
            .unwrap();
        let equal_x = op(builder, Operator::Equal, boolean, &[chosen, x]);
        let equal_y = op(builder, Operator::Equal, boolean, &[chosen, y]);
        let no_condition = op(builder, Operator::Not, boolean, &[condition]);
        let if_true = op(builder, Operator::Implies, boolean, &[condition, equal_x]);
        let if_false = op(
            builder,
            Operator::Implies,
            boolean,
            &[no_condition, equal_y],
        );
        let body = op(builder, Operator::And, boolean, &[if_true, if_false]);
        quantify(builder, &[], OriginalKind::Forall, &environment, body)
    });
    let candidate = fixture.candidate(&snapshot, &Tables::default());
    let EvaluationOutcome::Satisfied(evaluation) = run(&snapshot, &candidate) else {
        panic!("expected selected values")
    };
    assert_eq!(evaluation.visited_assignments, 8);
}

#[test]
fn every_two_element_relation_matches_four_independent_quantifier_truth_tables() {
    let fixture = Fixture::new();
    for bits in 0..16 {
        let matrix = [
            [bits & 1 != 0, bits & 2 != 0],
            [bits & 4 != 0, bits & 8 != 0],
        ];
        let tables = Tables {
            q: matrix,
            ..Tables::default()
        };
        let expected = [
            matrix.iter().flatten().all(|&value| value),
            matrix.iter().flatten().any(|&value| value),
            (matrix[0][0] || matrix[0][1]) && (matrix[1][0] || matrix[1][1]),
            (matrix[0][0] && matrix[1][0]) || (matrix[0][1] && matrix[1][1]),
        ];
        for (reading, expected) in expected.into_iter().enumerate() {
            let snapshot = if reading >= 2 {
                alternation_formula(&fixture, reading == 2)
            } else {
                fixture.capture(|builder| {
                    let x = builder.bound(&[fixture.u, fixture.u], 1).unwrap();
                    let y = builder.bound(&[fixture.u, fixture.u], 0).unwrap();
                    let body = predicate(builder, fixture.q, fixture.seed.bool_sort(), &[x, y]);
                    quantify(
                        builder,
                        &[],
                        if reading == 0 {
                            OriginalKind::Forall
                        } else {
                            OriginalKind::Exists
                        },
                        &[fixture.u, fixture.u],
                        body,
                    )
                })
            };
            let candidate = fixture.candidate(&snapshot, &tables);
            assert_eq!(
                truth(&run(&snapshot, &candidate)),
                expected,
                "matrix {bits}, reading {reading}"
            );
        }
    }
}

#[test]
fn ground_root_mapper_refuses_terms_outside_the_capture() {
    let fixture = Fixture::new();
    let candidate = fixture.candidate(&fixture.seed, &Tables::default());
    let control = control();
    let mut poller = Poller::new(&control);
    let checked =
        qf_uf::validate_candidate(&fixture.seed, candidate.candidate(), &mut poller).unwrap();
    let evaluator = Evaluator {
        snapshot: &fixture.seed,
        candidate: candidate.candidate(),
        checked: &checked,
        originals: candidate
            .candidate()
            .binding()
            .originals(&fixture.seed)
            .unwrap(),
        control: &control,
        budget: EvaluationBudget::default(),
        universes: HashMap::new(),
        environments: Environments::default(),
        cache: HashMap::new(),
        cache_log: Vec::new(),
        storage: Poller::new(&control),
        argument_values: Vec::new(),
        distinct_marks: Vec::new(),
        distinct_epoch: 0,
        witnesses: Vec::new(),
        visited_assignments: 0,
        visited_nodes: 0,
    };
    let foreign_term = Session::new().bool_const(false).unwrap();
    assert_eq!(
        evaluator.node(OriginalFormulaRef::Ground(foreign_term)),
        Err(EvaluationFailure::Rejected(CandidateError::Ground(
            qf_uf::CandidateError::MissingTermValue(foreign_term)
        )))
    );
}
