#![cfg(test)]

use std::cell::Cell;
use std::time::Duration;

use crate::certify::real_eval::{
    RealArtifactError, RealBound, RealExceptionalInterpretation, RealExceptionalOperator,
    RealFalseRoot, RealIncomplete, RealRationalDefect, RealValueSite,
};
use crate::engine::lra::atoms::solver::{AtomSolver, Check};
use crate::engine::lra::atoms::{AtomTable, Expression, Relation};
use crate::query::{CancellationToken, CheckLimits};
use crate::term::Context;

use super::*;

struct Fixture {
    context: Context,
    arena: IrArena,
    real: Sort,
    boolean: Sort,
    constants: Vec<DeclaredConstant>,
}

impl Fixture {
    fn new() -> Self {
        let mut context = Context::new();
        let boolean = context.bool_sort();
        let mut arena = IrArena::try_new(boolean).unwrap();
        let real = arena.intern_real_sort(&mut context).unwrap();
        Self {
            context,
            arena,
            real,
            boolean,
            constants: Vec::new(),
        }
    }

    fn variable(&mut self, name: &str, sort: Sort) -> IrId {
        let declaration = self.context.declare(name, &[], sort).unwrap();
        let node = self
            .arena
            .intern_application(declaration, &[], sort, &[])
            .unwrap();
        self.constants.push(DeclaredConstant {
            name: name.into(),
            node,
            sort,
        });
        node
    }

    fn number(&mut self, value: &str) -> IrId {
        self.arena
            .intern_real_constant(self.real, q(value))
            .unwrap()
    }

    fn boolean(&mut self, operator: Operator, arguments: &[IrId]) -> IrId {
        self.arena
            .intern_ground(operator, self.boolean, arguments)
            .unwrap()
    }

    fn capture(&self, assertions: &[IrId], assumptions: &[IrId]) -> OriginalProblem {
        OriginalProblem::capture(
            &self.arena,
            &self.constants,
            assertions,
            assumptions,
            self.real,
            self.boolean,
            &control(),
        )
        .unwrap()
    }
}

fn q(value: &str) -> ExactRational {
    ExactRational::parse(value).unwrap()
}

fn control() -> CheckControl {
    CheckControl::new(&CheckLimits::default())
}

fn accepted(outcome: RealEvaluation, assertions: usize, assumptions: usize) {
    let RealEvaluation::Decided(verdict) = outcome else {
        panic!("original model was not evaluated: {outcome:?}");
    };
    assert_eq!(verdict.assertions.as_ref(), vec![true; assertions]);
    assert_eq!(verdict.assumptions.as_ref(), vec![true; assumptions]);
    assert_eq!(verdict.first_false, None);
}

fn expected_false(outcome: RealEvaluation, expected: RealFalseRoot) {
    let RealEvaluation::Decided(verdict) = outcome else {
        panic!("false original was not evaluated: {outcome:?}");
    };
    assert_eq!(verdict.first_false, Some(expected));
}

fn atom(
    table: &mut AtomTable,
    variable: u32,
    relation: Relation,
    value: &str,
) -> crate::engine::lra::atoms::Literal {
    table
        .intern(
            &Expression {
                terms: vec![(variable, q("1"))],
                constant: q("0"),
            },
            relation,
            &Expression {
                terms: Vec::new(),
                constant: q(value),
            },
        )
        .unwrap()
}

#[test]
fn native_arithmetic_is_checked_on_original_operations() {
    let mut fixture = Fixture::new();
    let x = fixture.variable("x", fixture.real);
    let y = fixture.variable("y", fixture.real);
    let sum = fixture.arena.intern_real_add(&[x, y]).unwrap();
    let sub = fixture.arena.intern_real_subtract(x, y).unwrap();
    let neg = fixture.arena.intern_real_negate(y).unwrap();
    let scale = fixture.arena.intern_real_scale(x, q("-2/3")).unwrap();
    let product = fixture.number("7/11");
    let product = fixture.arena.intern_real_mul(x, product).unwrap();
    let divisor = fixture.number("3/5");
    let quotient = fixture.arena.intern_real_div(y, divisor).unwrap();
    let expected = ["11/14", "31/14", "5/7", "-1", "21/22", "-25/21"];
    let mut assertions = Vec::new();
    for (term, expected) in [sum, sub, neg, scale, product, quotient]
        .into_iter()
        .zip(expected)
    {
        let value = fixture.number(expected);
        assertions.push(fixture.arena.intern_real_equal(term, value).unwrap());
    }
    for comparison in [
        RealComparison::Le,
        RealComparison::Lt,
        RealComparison::Ge,
        RealComparison::Gt,
    ] {
        let (left, right) = match comparison {
            RealComparison::Le | RealComparison::Lt => (y, x),
            RealComparison::Ge | RealComparison::Gt => (x, y),
        };
        assertions.push(
            fixture
                .arena
                .intern_real_compare(comparison, left, right)
                .unwrap(),
        );
    }
    assertions.push(fixture.arena.intern_real_distinct(&[x, y, sum]).unwrap());
    let original = fixture.capture(&assertions, &[]);
    let model = original
        .model(&[x, y], &[q("3/2"), q("-5/7")], &[], &control())
        .unwrap();
    accepted(
        original.evaluate(&model, &RealLimits::unbounded(), &control()),
        11,
        0,
    );
    assert_eq!(original.constants().len(), 2);
    assert_eq!(original.symbol_index(x), Some(0));
    assert!(original.node_index(quotient).is_some());
    assert_eq!(original.roots().assertions.len(), 11);
}

#[test]
fn boolean_equality_ite_and_real_branch_retain_original_meaning() {
    let mut fixture = Fixture::new();
    let x = fixture.variable("x", fixture.real);
    let b = fixture.variable("b", fixture.boolean);
    let c = fixture.variable("c", fixture.boolean);
    let not_c = fixture.boolean(Operator::Not, &[c]);
    let equal = fixture.boolean(Operator::Equal, &[b, not_c]);
    let ite = fixture.boolean(Operator::Ite, &[b, c, not_c]);
    let not_ite = fixture.boolean(Operator::Not, &[ite]);
    let distinct = fixture.boolean(Operator::Distinct, &[b, c]);
    let xor = fixture.boolean(Operator::Xor, &[b, c]);
    let implies = fixture.boolean(Operator::Implies, &[c, b]);
    let or = fixture.boolean(Operator::Or, &[b, c]);
    let conjunction = fixture.boolean(Operator::And, &[equal, distinct, xor, implies, or, not_ite]);
    let minus = fixture.arena.intern_real_negate(x).unwrap();
    let branch = fixture.arena.intern_real_ite(b, x, minus).unwrap();
    let branch = fixture.arena.intern_real_scale(branch, q("3/2")).unwrap();
    let value = fixture.number("3");
    let arithmetic = fixture.arena.intern_real_equal(branch, value).unwrap();
    let original = fixture.capture(&[conjunction, arithmetic], &[]);
    let model = original
        .model(&[x], &[q("2")], &[(b, true), (c, false)], &control())
        .unwrap();
    accepted(
        original.evaluate(&model, &RealLimits::unbounded(), &control()),
        2,
        0,
    );
    let wrong = original
        .model(&[x], &[q("2")], &[(b, false), (c, false)], &control())
        .unwrap();
    expected_false(
        original.evaluate(&wrong, &RealLimits::unbounded(), &control()),
        RealFalseRoot::Assertion { position: 0 },
    );
}

#[test]
fn one_simplex_snapshot_resolves_delta_and_includes_unused_constants() {
    let mut fixture = Fixture::new();
    let x = fixture.variable("x", fixture.real);
    let y = fixture.variable("y", fixture.real);
    let z = fixture.variable("z", fixture.real);
    let zero = fixture.number("0");
    let half = fixture.number("1/2");
    let third = fixture.number("1/3");
    let lower = fixture
        .arena
        .intern_real_compare(RealComparison::Gt, x, zero)
        .unwrap();
    let upper = fixture
        .arena
        .intern_real_compare(RealComparison::Lt, x, half)
        .unwrap();
    let equality = fixture.arena.intern_real_equal(y, third).unwrap();
    let original = fixture.capture(&[lower, upper, equality], &[]);
    let mut table = AtomTable::new(3).unwrap();
    let literals = [
        atom(&mut table, 0, Relation::Greater, "0"),
        atom(&mut table, 0, Relation::Less, "1/2"),
        atom(&mut table, 1, Relation::Equal, "1/3"),
    ];
    let mut solver = AtomSolver::new(table);
    for literal in literals {
        solver.assert(literal).unwrap();
    }
    assert_eq!(solver.check(&control(), 100_000).unwrap(), Check::Feasible);
    let snapshot = solver.model().unwrap();
    assert_eq!(snapshot.values, [q("1/8"), q("1/3"), q("0")]);
    let model = original
        .model(&[x, y, z], &snapshot.values, &[], &control())
        .unwrap();
    assert_eq!(model.values.len(), 3);
    accepted(
        original.evaluate(&model, &RealLimits::unbounded(), &control()),
        3,
        0,
    );
}

#[test]
fn wrong_candidate_value_is_red_on_the_original_assertion() {
    let mut fixture = Fixture::new();
    let x = fixture.variable("x", fixture.real);
    let two = fixture.number("2");
    let bound = fixture
        .arena
        .intern_real_compare(RealComparison::Ge, x, two)
        .unwrap();
    let original = fixture.capture(&[bound], &[]);
    let wrong = original.model(&[x], &[q("0")], &[], &control()).unwrap();
    expected_false(
        original.evaluate(&wrong, &RealLimits::unbounded(), &control()),
        RealFalseRoot::Assertion { position: 0 },
    );
}

#[test]
fn dropped_bound_is_red_even_when_the_simplex_accepts_its_snapshot() {
    let mut fixture = Fixture::new();
    let x = fixture.variable("x", fixture.real);
    let two = fixture.number("2");
    let bound = fixture
        .arena
        .intern_real_compare(RealComparison::Ge, x, two)
        .unwrap();
    let original = fixture.capture(&[bound], &[]);
    let mut table = AtomTable::new(1).unwrap();
    let retained = atom(&mut table, 0, Relation::GreaterEqual, "0");
    let mut solver = AtomSolver::new(table);
    solver.assert(retained).unwrap();
    assert_eq!(solver.check(&control(), 100_000).unwrap(), Check::Feasible);
    let snapshot = solver.model().unwrap();
    let model = original
        .model(&[x], &snapshot.values, &[], &control())
        .unwrap();
    expected_false(
        original.evaluate(&model, &RealLimits::unbounded(), &control()),
        RealFalseRoot::Assertion { position: 0 },
    );
}

#[test]
fn assertion_occurrences_and_assumptions_keep_their_positions() {
    let mut fixture = Fixture::new();
    let b = fixture.variable("b", fixture.boolean);
    let not_b = fixture.boolean(Operator::Not, &[b]);
    let original = fixture.capture(&[b, b, b], &[b, not_b, not_b]);
    assert_eq!(original.roots().assertions.len(), 3);
    assert_eq!(original.roots().assumptions.len(), 3);
    assert_eq!(
        original.roots().assertions[0].node,
        original.roots().assertions[2].node
    );
    let model = original.model(&[], &[], &[(b, true)], &control()).unwrap();
    expected_false(
        original.evaluate(&model, &RealLimits::unbounded(), &control()),
        RealFalseRoot::Assumption { position: 1 },
    );
}

#[test]
fn full_census_includes_unused_real_and_boolean_declarations() {
    let mut fixture = Fixture::new();
    let x = fixture.variable("x", fixture.real);
    let unused = fixture.variable("unused", fixture.real);
    let unused_bool = fixture.variable("unused_bool", fixture.boolean);
    let truth = fixture.boolean(Operator::BoolConst(true), &[]);
    let original = fixture.capture(&[truth], &[]);
    let model = original
        .model(
            &[x, unused],
            &[q("7/11"), q("0")],
            &[(unused_bool, false)],
            &control(),
        )
        .unwrap();
    assert_eq!(model.symbol_values.len(), 3);
    assert!(model.symbol_values.iter().all(Option::is_some));
    accepted(
        original.evaluate(&model, &RealLimits::unbounded(), &control()),
        1,
        0,
    );
    assert_eq!(
        original
            .model(&[x], &[q("7/11")], &[(unused_bool, false)], &control())
            .err(),
        Some(OriginalError::MissingModelValue(unused))
    );
    assert_eq!(
        original
            .model(&[x, unused], &[q("7/11"), q("0")], &[], &control())
            .err(),
        Some(OriginalError::MissingModelValue(unused_bool))
    );
}

#[test]
fn census_omissions_and_duplicate_declarations_are_typed() {
    let mut fixture = Fixture::new();
    let b = fixture.variable("b", fixture.boolean);
    let original = OriginalProblem::capture(
        &fixture.arena,
        &[],
        &[b],
        &[],
        fixture.real,
        fixture.boolean,
        &control(),
    );
    assert_eq!(original.err(), Some(OriginalError::UndeclaredConstant(b)));
    let mut duplicate = fixture.constants.clone();
    duplicate.push(duplicate[0].clone());
    let original = OriginalProblem::capture(
        &fixture.arena,
        &duplicate,
        &[b],
        &[],
        fixture.real,
        fixture.boolean,
        &control(),
    );
    assert_eq!(original.err(), Some(OriginalError::DuplicateDeclaration(b)));
    let c = fixture.variable("c", fixture.boolean);
    let mut names = fixture.constants.clone();
    names[1].name = names[0].name.clone();
    assert_eq!(
        OriginalProblem::capture(
            &fixture.arena,
            &names,
            &[c],
            &[],
            fixture.real,
            fixture.boolean,
            &control()
        )
        .err(),
        Some(OriginalError::DuplicateName("b".into()))
    );
}

#[test]
fn model_census_rejects_duplicate_missing_and_wrong_sort_entries() {
    let mut fixture = Fixture::new();
    let x = fixture.variable("x", fixture.real);
    let b = fixture.variable("b", fixture.boolean);
    let original = fixture.capture(&[b], &[]);
    assert_eq!(
        original.model(&[x], &[], &[(b, true)], &control()).err(),
        Some(OriginalError::ModelEntryCount {
            variables: 1,
            values: 0
        })
    );
    assert_eq!(
        original
            .model(&[x, x], &[q("0"), q("1")], &[(b, true)], &control())
            .err(),
        Some(OriginalError::DuplicateModelVariable(x))
    );
    assert_eq!(
        original
            .model(&[x], &[q("0")], &[(x, true)], &control())
            .err(),
        Some(OriginalError::UnexpectedBooleanValue(x))
    );
    let wrong_sort = original
        .model(&[x, b], &[q("0"), q("1")], &[], &control())
        .unwrap();
    assert!(matches!(
        original.evaluate(&wrong_sort, &RealLimits::unbounded(), &control()),
        RealEvaluation::Rejected(RealArtifactError::SymbolValueSort { symbol: 1, .. })
    ));
}

#[test]
fn malformed_rational_candidate_is_rejected_by_certifier() {
    let mut fixture = Fixture::new();
    let x = fixture.variable("x", fixture.real);
    let truth = fixture.boolean(Operator::BoolConst(true), &[]);
    let original = fixture.capture(&[truth], &[]);
    let mut model = original.model(&[x], &[q("1")], &[], &control()).unwrap();
    model.values[0] = RealEvalValue::Real(RealRational::from_parts(
        rug::Integer::from(2),
        rug::Integer::from(2),
    ));
    assert_eq!(
        original.evaluate(&model, &RealLimits::unbounded(), &control()),
        RealEvaluation::Rejected(RealArtifactError::MalformedRational {
            site: RealValueSite::ModelValue(0),
            defect: RealRationalDefect::NonReduced
        })
    );
}

#[test]
fn uf_applications_are_refused_before_candidate_evaluation() {
    let mut fixture = Fixture::new();
    let x = fixture.variable("x", fixture.real);
    let declaration = fixture
        .context
        .declare("f", &[fixture.real], fixture.real)
        .unwrap();
    let application = fixture
        .arena
        .intern_application(declaration, &[fixture.real], fixture.real, &[x])
        .unwrap();
    let original = fixture.arena.intern_real_equal(application, x).unwrap();
    assert_eq!(
        OriginalProblem::capture(
            &fixture.arena,
            &fixture.constants,
            &[original],
            &[],
            fixture.real,
            fixture.boolean,
            &control()
        )
        .err(),
        Some(OriginalError::UnsupportedFunction(application))
    );
}

#[test]
fn evaluator_node_and_rational_bounds_are_incomplete() {
    let mut fixture = Fixture::new();
    let x = fixture.variable("x", fixture.real);
    let zero = fixture.number("0");
    let sum = fixture.arena.intern_real_add(&[x, zero]).unwrap();
    let bound = fixture
        .arena
        .intern_real_compare(RealComparison::Ge, sum, zero)
        .unwrap();
    let original = fixture.capture(&[bound], &[]);
    let model = original.model(&[x], &[q("1024")], &[], &control()).unwrap();
    assert!(matches!(
        original.evaluate(
            &model,
            &RealLimits {
                unique_nodes: 0,
                rational_bits: usize::MAX
            },
            &control()
        ),
        RealEvaluation::Incomplete(RealIncomplete::BoundExhausted {
            bound: RealBound::UniqueNodes(0),
            ..
        })
    ));
    assert!(matches!(
        original.evaluate(
            &model,
            &RealLimits {
                unique_nodes: usize::MAX,
                rational_bits: 3
            },
            &control()
        ),
        RealEvaluation::Incomplete(RealIncomplete::BoundExhausted {
            bound: RealBound::RationalBits(3),
            ..
        })
    ));
}

#[test]
fn stopped_capture_model_and_evaluator_are_typed() {
    let mut fixture = Fixture::new();
    let b = fixture.variable("b", fixture.boolean);
    let original = fixture.capture(&[b], &[]);
    let model = original.model(&[], &[], &[(b, true)], &control()).unwrap();
    let cancellation = CancellationToken::new();
    cancellation.cancel();
    let stopped = CheckControl::new(&CheckLimits {
        cancellation: Some(cancellation),
        ..CheckLimits::default()
    });
    assert_eq!(
        OriginalProblem::capture(
            &fixture.arena,
            &fixture.constants,
            &[b],
            &[],
            fixture.real,
            fixture.boolean,
            &stopped
        )
        .err(),
        Some(OriginalError::Stopped(StopReason::Cancelled))
    );
    assert_eq!(
        original.model(&[], &[], &[(b, true)], &stopped).err(),
        Some(OriginalError::Stopped(StopReason::Cancelled))
    );
    assert_eq!(
        original.evaluate(&model, &RealLimits::unbounded(), &stopped),
        RealEvaluation::Stopped(StopReason::Cancelled)
    );
}

fn stop_during_model_validation(values: usize, exceptional: bool) -> RealEvaluation {
    let mut fixture = Fixture::new();
    let truth = fixture.boolean(Operator::BoolConst(true), &[]);
    let original = fixture.capture(&[truth], &[]);
    let mut model = original.model(&[], &[], &[], &control()).unwrap();
    model.values =
        vec![RealEvalValue::Real(RealRational::parse("0").unwrap()); values].into_boxed_slice();
    if exceptional {
        model.exceptional = Box::new([RealExceptionalInterpretation {
            operator: RealExceptionalOperator::Division,
            rows: Box::new([]),
            default: 0,
        }]);
    }
    let reads = Cell::new(0);
    let limited = CheckControl::with_test_clock(
        &CheckLimits {
            timeout: Some(Duration::from_secs(1)),
            ..CheckLimits::default()
        },
        move || {
            let read = reads.get();
            reads.set(read + 1);
            if read == 0 {
                Duration::ZERO
            } else {
                Duration::from_secs(1)
            }
        },
    );
    original.evaluate(&model, &RealLimits::unbounded(), &limited)
}

#[test]
fn stop_during_model_values_is_typed_without_a_panic() {
    assert_eq!(
        stop_during_model_validation(2048, false),
        RealEvaluation::Stopped(StopReason::TimedOut)
    );
}

#[test]
fn stop_during_exceptional_model_validation_is_typed_without_a_panic() {
    assert_eq!(
        stop_during_model_validation(1023, true),
        RealEvaluation::Stopped(StopReason::TimedOut)
    );
}

#[test]
fn deep_original_dag_exports_and_evaluates_without_recursion() {
    let mut fixture = Fixture::new();
    let x = fixture.variable("x", fixture.real);
    let zero = fixture.number("0");
    let mut term = x;
    for _ in 0..20_000 {
        term = fixture.arena.intern_real_add(&[term, zero]).unwrap();
    }
    let assertion = fixture.arena.intern_real_equal(term, x).unwrap();
    let original = fixture.capture(&[assertion], &[]);
    assert!(original.nodes().len() > 20_000);
    let model = original.model(&[x], &[q("5/9")], &[], &control()).unwrap();
    accepted(
        original.evaluate(&model, &RealLimits::unbounded(), &control()),
        1,
        0,
    );
}

#[test]
fn unused_atom_sources_export_without_becoming_assertions() {
    let mut fixture = Fixture::new();
    let x = fixture.variable("x", fixture.real);
    let zero = fixture.number("0");
    let predicate = fixture
        .arena
        .intern_real_compare(RealComparison::Lt, x, zero)
        .unwrap();
    let truth = fixture.boolean(Operator::BoolConst(true), &[]);
    let original = OriginalProblem::capture_with_sources(
        &fixture.arena,
        &fixture.constants,
        OriginalRoots {
            assertions: &[truth],
            assumptions: &[],
            sources: &[predicate],
            lemmas: &[],
        },
        fixture.real,
        fixture.boolean,
        &control(),
    )
    .unwrap();
    assert!(original.node_index(predicate).is_some());
    assert_eq!(original.roots().assertions.len(), 1);
    let model = original.model(&[x], &[q("1")], &[], &control()).unwrap();
    accepted(
        original.evaluate(&model, &RealLimits::unbounded(), &control()),
        1,
        0,
    );
}
