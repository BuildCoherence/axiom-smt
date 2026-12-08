use std::time::Instant;

use rug::Rational;

use crate::check_control::CheckControl;
use crate::query::{CancellationToken, CheckLimits};

use super::super::delta::rational;
use super::super::tests::{control, independent, q};
use super::solver::{AtomSolver, Check};
use super::table::TableError;
use super::{normalize, AtomTable, Expression, Literal, Relation};

pub(super) fn expression(terms: &[(u32, &str)], constant: &str) -> Expression {
    Expression {
        terms: terms
            .iter()
            .map(|(variable, coefficient)| (*variable, q(coefficient)))
            .collect(),
        constant: q(constant),
    }
}

pub(super) fn intern(
    table: &mut AtomTable,
    terms: &[(u32, &str)],
    relation: Relation,
    value: &str,
) -> Literal {
    table
        .intern(&expression(terms, "0"), relation, &expression(&[], value))
        .unwrap()
}

fn original_value(expression: &Expression, point: &[Rational]) -> Rational {
    expression.terms.iter().fold(
        independent(&expression.constant),
        |sum, (variable, coefficient)| {
            sum + independent(coefficient) * &point[usize::try_from(*variable).unwrap()]
        },
    )
}

pub(super) fn holds(relation: Relation, a: &Rational, b: &Rational) -> bool {
    match relation {
        Relation::LessEqual => a <= b,
        Relation::Less => a < b,
        Relation::GreaterEqual => a >= b,
        Relation::Greater => a > b,
        Relation::Equal => a == b,
        Relation::Distinct => a != b,
    }
}

#[path = "tests_cross_check.rs"]
mod cross_check;

pub(crate) use cross_check::{accepts, cross_checks};

#[test]
fn preferred_phases_use_current_bounds_equalities_and_strict_infinitesimals() {
    let mut table = AtomTable::new(2).unwrap();
    let le = intern(&mut table, &[(0, "1")], Relation::LessEqual, "0");
    let lt = intern(&mut table, &[(0, "1")], Relation::Less, "0");
    let sum = intern(&mut table, &[(0, "1"), (1, "1")], Relation::LessEqual, "0");
    let equal = intern(&mut table, &[(0, "1")], Relation::Equal, "0");
    let constant = intern(&mut table, &[], Relation::LessEqual, "0");
    let mut solver = AtomSolver::new(table);
    assert_eq!(solver.preferred_phase(le), None);
    assert_eq!(solver.check(&control(), 100).unwrap(), Check::Feasible);
    for (literal, phase) in [(le, true), (lt, false), (sum, true), (equal, true)] {
        assert_eq!(solver.preferred_phase(literal), Some(phase));
        assert_eq!(solver.preferred_phase(literal.complement()), Some(!phase));
    }
    for literal in [constant, Literal(u32::MAX)] {
        assert_eq!(solver.preferred_phase(literal), None);
    }
    let fresh = solver
        .intern_root(
            &expression(&[(0, "1"), (1, "2")], "0"),
            Relation::LessEqual,
            &Expression::zero(),
        )
        .unwrap();
    assert_eq!(solver.preferred_phase(fresh), None);
    assert_eq!(solver.check(&control(), 100).unwrap(), Check::Feasible);
    assert_eq!(solver.preferred_phase(fresh), Some(true));
    solver.push();
    solver.assert(le.complement()).unwrap();
    assert_eq!(solver.preferred_phase(le), None);
    assert_eq!(solver.check(&control(), 100).unwrap(), Check::Feasible);
    assert_eq!(solver.preferred_phase(le), Some(false));
    assert_eq!(solver.preferred_phase(lt.complement()), Some(true));
    assert_eq!(solver.preferred_phase(equal), Some(false));
    assert_eq!(solver.preferred_phase(equal.complement()), Some(true));
    solver.pop(1).unwrap();
    assert_eq!(solver.preferred_phase(le), None);
}

#[test]
fn preferred_phases_decline_graph_state_and_unknown_kernel_variables() {
    let mut table = AtomTable::new(1).unwrap();
    let bound = intern(&mut table, &[(0, "1")], Relation::LessEqual, "0");
    let mut solver = AtomSolver::new(table);
    solver.enable_difference(&control()).unwrap();
    assert_eq!(solver.check(&control(), 100).unwrap(), Check::Feasible);
    assert_eq!(solver.preferred_phase(bound), None);
    let mut kernel = super::super::tableau::Simplex::default();
    assert_eq!(
        kernel.check(&control(), 100),
        super::super::tableau::CheckResult::Feasible
    );
    assert_eq!(
        kernel.bound_holds(0, super::super::tableau::Side::Upper, &q("0"), false),
        None
    );
}

#[test]
fn negative_divisor_flips_relation() {
    let atom = normalize(
        &expression(&[(0, "-1")], "0"),
        Relation::LessEqual,
        &expression(&[], "-1"),
        1,
    )
    .unwrap();
    assert_eq!(atom.relation, Relation::GreaterEqual);
    assert_eq!(atom.value, q("1"));
}

#[test]
fn complement_changes_side_and_strictness() {
    let atom = normalize(
        &expression(&[(0, "1")], "0"),
        Relation::LessEqual,
        &Expression::zero(),
        1,
    )
    .unwrap();
    assert_eq!(atom.complement().relation, Relation::Greater);
    assert!(!atom.complement().relation.holds(&q("0"), &q("0")));
}

#[test]
fn constants_move_to_the_opposite_side() {
    let atom = normalize(
        &expression(&[(0, "1")], "1"),
        Relation::LessEqual,
        &Expression::zero(),
        1,
    )
    .unwrap();
    assert_eq!(atom.value, q("-1"));
}

#[test]
fn different_coefficients_do_not_share_rows() {
    let mut table = AtomTable::new(2).unwrap();
    let a = intern(&mut table, &[(0, "1"), (1, "1")], Relation::LessEqual, "0");
    let b = intern(&mut table, &[(0, "1"), (1, "2")], Relation::LessEqual, "0");
    assert_eq!(table.row_count(), 2);
    let ar = table.row_for(&table.normalized(a).unwrap()).unwrap();
    let br = table.row_for(&table.normalized(b).unwrap()).unwrap();
    assert_ne!(ar, br);
}

#[test]
fn equality_has_distinct_bound_tags_and_one_clause_literal() {
    let mut table = AtomTable::new(1).unwrap();
    let eq = intern(&mut table, &[(0, "1")], Relation::Equal, "1");
    let upper = intern(&mut table, &[(0, "1")], Relation::LessEqual, "0");
    assert_eq!(table.bound_count(), 4);
    assert_eq!(table.bound(0).unwrap().literal, eq);
    assert_eq!(table.bound(1).unwrap().literal, eq);
    let mut solver = AtomSolver::new(table);
    solver.assert(eq).unwrap();
    solver.assert(eq).unwrap();
    solver.assert(upper).unwrap();
    let Check::Conflict { key, explanation } = solver.check(&control(), 100).unwrap() else {
        panic!("inconsistent equality");
    };
    assert!(accepts(&solver, &explanation));
    assert_eq!(explanation.clause.len(), 2);
    assert_eq!(solver.explain(key).unwrap(), &explanation);
}

#[test]
fn strict_bound_cannot_be_relaxed() {
    let mut table = AtomTable::new(1).unwrap();
    let lower = intern(&mut table, &[(0, "1")], Relation::GreaterEqual, "0");
    let upper = intern(&mut table, &[(0, "1")], Relation::Less, "0");
    let mut solver = AtomSolver::new(table);
    solver.assert(lower).unwrap();
    solver.assert(upper).unwrap();
    let Check::Conflict { explanation, .. } = solver.check(&control(), 100).unwrap() else {
        panic!("strict contradiction");
    };
    assert!(accepts(&solver, &explanation));
}

#[test]
fn false_equality_requires_a_split() {
    let mut table = AtomTable::new(1).unwrap();
    let eq = intern(&mut table, &[(0, "1")], Relation::Equal, "0");
    let mut solver = AtomSolver::new(table);
    solver.assert(eq.complement()).unwrap();
    let Check::SplitNeeded { clause } = solver.check(&control(), 100).unwrap() else {
        panic!("disequality requires a split");
    };
    assert_eq!(clause.len(), 3);
    assert!(clause.contains(&eq));
    solver.assert(clause[0]).unwrap();
    assert_eq!(solver.check(&control(), 100).unwrap(), Check::Feasible);
    assert_ne!(solver.model().unwrap().values[0], q("0"));
}

/// A check over many disequalities that were all split already computes the
/// table's model once, not once per disequality.
#[test]
fn split_disequalities_share_one_model_per_check() {
    let variables = 60;
    let mut table = AtomTable::new(variables).unwrap();
    let equalities: Vec<_> = (0..variables)
        .map(|variable| intern(&mut table, &[(variable, "1")], Relation::Equal, "1"))
        .collect();
    let mut solver = AtomSolver::new(table);
    for equality in &equalities {
        solver.assert(equality.complement()).unwrap();
    }
    let mut checks = 0;
    loop {
        checks += 1;
        match solver.check(&control(), 100).unwrap() {
            Check::SplitNeeded { .. } => continue,
            Check::Feasible => break,
            other => panic!("unexpected {other:?}"),
        }
    }
    assert_eq!(checks, equalities.len() + 1);
    let models = solver.table().kernel.models_computed();
    assert!(models <= checks, "{models} models in {checks} checks");
    assert_eq!(
        solver.model().unwrap().values,
        vec![q("0"); equalities.len()]
    );
}

#[test]
fn split_clause_retains_equality_case() {
    let mut table = AtomTable::new(1).unwrap();
    let eq = intern(&mut table, &[(0, "1")], Relation::Equal, "0");
    let mut solver = AtomSolver::new(table);
    solver.assert(eq.complement()).unwrap();
    let Check::SplitNeeded { clause } = solver.check(&control(), 100).unwrap() else {
        panic!("split expected");
    };
    for point in [-1, 0, 1] {
        assert!(clause.iter().any(|literal| {
            let atom = solver.table().normalized(*literal).unwrap();
            atom.relation.holds(&rational(point), &atom.value)
        }));
    }
}

#[test]
fn conflict_clause_includes_every_premise() {
    let mut table = AtomTable::new(2).unwrap();
    let sum = intern(
        &mut table,
        &[(0, "1"), (1, "1")],
        Relation::GreaterEqual,
        "1",
    );
    let a = intern(&mut table, &[(0, "1")], Relation::LessEqual, "0");
    let b = intern(&mut table, &[(1, "1")], Relation::LessEqual, "0");
    let mut solver = AtomSolver::new(table);
    for literal in [sum, a, b] {
        solver.assert(literal).unwrap();
    }
    let Check::Conflict { explanation, .. } = solver.check(&control(), 100).unwrap() else {
        panic!("blocked row");
    };
    assert!(accepts(&solver, &explanation));
    assert_eq!(explanation.clause.len(), 3);
    let mut missing = explanation.clone();
    missing.clause.pop();
    assert!(!accepts(&solver, &missing));
}

#[test]
fn equal_bound_tags_follow_assertion_order() {
    let mut table = AtomTable::new(2).unwrap();
    let redundant = intern(&mut table, &[(0, "1")], Relation::GreaterEqual, "0");
    let equality = intern(&mut table, &[(0, "1")], Relation::Equal, "0");
    let lower = intern(&mut table, &[(1, "1")], Relation::GreaterEqual, "0");
    let strict = intern(&mut table, &[(0, "1"), (1, "1")], Relation::Less, "0");
    let mut solver = AtomSolver::new(table);
    for literal in [equality, redundant, lower, strict] {
        solver.assert(literal).unwrap();
    }
    let Check::Conflict { explanation, .. } = solver.check(&control(), 100).unwrap() else {
        panic!("strict blocked row");
    };
    assert!(accepts(&solver, &explanation));
}

#[test]
fn repeated_assertions_preserve_scope_and_assertion_order() {
    let mut table = AtomTable::new(1).unwrap();
    let lower = intern(&mut table, &[(0, "1")], Relation::GreaterEqual, "0");
    let stronger = intern(&mut table, &[(0, "1")], Relation::GreaterEqual, "1");
    let mut solver = AtomSolver::new(table);
    solver.assert(lower).unwrap();
    assert_eq!(solver.check(&control(), 100).unwrap(), Check::Feasible);
    solver.push();
    solver.assert(lower).unwrap();
    assert_eq!(solver.model().unwrap().values, vec![q("0")]);
    solver.assert(stronger).unwrap();
    assert_eq!(solver.assertion_order(), &[lower, stronger]);
    let mut copy = solver.clone();
    copy.pop(1).unwrap();
    assert_eq!(copy.assertion_order(), &[lower]);
    assert!(copy.asserted().contains(&lower));
    assert!(!copy.asserted().contains(&stronger));
    assert_eq!(copy.check(&control(), 100).unwrap(), Check::Feasible);
    assert!(copy.model().unwrap().values[0] >= q("0"));
    copy.assert(stronger).unwrap();
    assert_eq!(copy.assertion_order(), &[lower, stronger]);
    copy.assert(lower.complement()).unwrap();
    let Check::Conflict { explanation, .. } = copy.check(&control(), 100).unwrap() else {
        panic!("opposite assertions conflict");
    };
    assert!(accepts(&copy, &explanation));
    assert_eq!(solver.assertion_order(), &[lower, stronger]);
    assert_eq!(solver.check(&control(), 100).unwrap(), Check::Feasible);
    assert_eq!(solver.model().unwrap().values, vec![q("1")]);
}

#[test]
fn pop_restores_all_requested_levels() {
    let mut table = AtomTable::new(1).unwrap();
    let root = intern(&mut table, &[(0, "1")], Relation::GreaterEqual, "0");
    let first = intern(&mut table, &[(0, "1")], Relation::GreaterEqual, "1");
    let second = intern(&mut table, &[(0, "1")], Relation::GreaterEqual, "2");
    let upper = intern(&mut table, &[(0, "1")], Relation::LessEqual, "0");
    let mut solver = AtomSolver::new(table);
    solver.assert(root).unwrap();
    solver.push();
    solver.assert(first).unwrap();
    solver.push();
    solver.assert(second).unwrap();
    solver.pop(2).unwrap();
    solver.assert(upper).unwrap();
    assert_eq!(solver.levels(), 0);
    assert_eq!(solver.check(&control(), 100).unwrap(), Check::Feasible);
    assert_eq!(solver.model().unwrap().values, vec![q("0")]);
    assert!(solver.pop(1).is_err());
}

#[test]
fn model_uses_a_safe_concrete_delta() {
    let mut table = AtomTable::new(1).unwrap();
    let lower = intern(&mut table, &[(0, "1")], Relation::Greater, "0");
    let upper = intern(&mut table, &[(0, "1")], Relation::Less, "1/100");
    let mut solver = AtomSolver::new(table);
    solver.assert(lower).unwrap();
    solver.assert(upper).unwrap();
    assert_eq!(solver.check(&control(), 100).unwrap(), Check::Feasible);
    let value = solver.model().unwrap().values[0].clone();
    assert!(value > q("0") && value < q("1/100"));
    let model = solver.model().unwrap();
    assert_eq!(
        model.evaluate(&expression(&[(0, "2")], "3")).unwrap(),
        value.mul(&q("2")).add(&q("3"))
    );
    assert!(model.evaluate(&expression(&[(1, "1")], "0")).is_err());
}

#[test]
fn constants_and_malformed_forms_are_typed() {
    let mut table = AtomTable::new(2).unwrap();
    let constant = normalize(&Expression::zero(), Relation::Less, &Expression::zero(), 2).unwrap();
    assert_eq!(table.row_for(&constant), Err(TableError::ConstantHasNoRow));
    let literal = table.intern_normalized(constant).unwrap();
    let mut solver = AtomSolver::new(table);
    solver.assert(literal).unwrap();
    let Check::Conflict { explanation, .. } = solver.check(&control(), 100).unwrap() else {
        panic!("false constant");
    };
    assert!(accepts(&solver, &explanation));
    assert!(normalize(
        &expression(&[(2, "0")], "0"),
        Relation::Equal,
        &Expression::zero(),
        2
    )
    .is_err());
    assert!(solver.assert(Literal(u32::MAX)).is_err());
    let mut table = AtomTable::new(2).unwrap();
    table.seal_rows();
    let form = normalize(
        &expression(&[(0, "1"), (1, "1")], "0"),
        Relation::Equal,
        &Expression::zero(),
        2,
    )
    .unwrap();
    assert_eq!(table.intern_normalized(form), Err(TableError::RowsSealed));
}

#[test]
fn adapter_preserves_budget_and_cancellation() {
    let table = AtomTable::new(1).unwrap();
    let mut solver = AtomSolver::new(table);
    assert_eq!(
        solver.check(&control(), 0).unwrap(),
        Check::Incomplete { pivot_budget: 0 }
    );
    let cancellation = CancellationToken::new();
    cancellation.cancel();
    let stop = CheckControl::new(&CheckLimits {
        cancellation: Some(cancellation),
        ..CheckLimits::default()
    });
    assert!(matches!(
        solver.check(&stop, 100).unwrap(),
        Check::Stopped(_)
    ));
}

struct Random(u64);
impl Random {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }
    fn small(&mut self) -> i64 {
        i64::try_from(self.next() % 11).unwrap() - 5
    }
}

#[test]
fn seeded_normalization_agrees_at_exact_points() {
    let started = Instant::now();
    let mut rng = Random(0x714a_692e_5ed1_29b3);
    let mut table = AtomTable::new(4).unwrap();
    let relations = [
        Relation::LessEqual,
        Relation::Less,
        Relation::GreaterEqual,
        Relation::Greater,
        Relation::Equal,
        Relation::Distinct,
    ];
    let mut equal = 0usize;
    let mut scales_shared = 0usize;
    for number in 0..100_000usize {
        let template = number % 64;
        let rotation = u32::try_from((number / 64) % 4).unwrap();
        let base = [
            (rotation, q("1")),
            (
                (1 + rotation) % 4,
                rational(i64::try_from(template % 8).unwrap() - 4),
            ),
            (
                (2 + rotation) % 4,
                rational(i64::try_from(template / 8).unwrap() - 4),
            ),
        ];
        let divisor = rational(if rng.next().is_multiple_of(2) { 1 } else { -1 })
            .mul(&rational(i64::try_from(rng.next() % 5 + 1).unwrap()));
        let offset = rational(rng.small());
        let common: Vec<_> = (0..4)
            .map(|variable| {
                (
                    variable,
                    rational(rng.small())
                        .div(&rational(i64::try_from(rng.next() % 5 + 1).unwrap()))
                        .unwrap(),
                )
            })
            .collect();
        let terms = base
            .iter()
            .map(|(variable, coefficient)| (*variable, coefficient.mul(&divisor)))
            .chain(common.clone())
            .chain([(3, offset.clone()), (3, offset.neg()), (0, rational(0))])
            .collect();
        let left = Expression {
            terms,
            constant: rational(rng.small()),
        };
        let right = Expression {
            terms: common
                .into_iter()
                .chain([(3, rational(1)), (3, rational(-1))])
                .collect(),
            constant: rational(rng.small())
                .div(&rational(i64::try_from(rng.next() % 7 + 1).unwrap()))
                .unwrap(),
        };
        let relation = relations[usize::try_from(rng.next() % 6).unwrap()];
        let normalized = normalize(&left, relation, &right, 4).unwrap();
        let literal = table.intern_normalized(normalized.clone()).unwrap();
        let scaled_left = Expression {
            terms: left
                .terms
                .iter()
                .map(|(v, c)| (*v, c.mul(&q("-7/3"))))
                .collect(),
            constant: left.constant.mul(&q("-7/3")),
        };
        let scaled_right = Expression {
            terms: right
                .terms
                .iter()
                .map(|(v, c)| (*v, c.mul(&q("-7/3"))))
                .collect(),
            constant: right.constant.mul(&q("-7/3")),
        };
        let flipped = match relation {
            Relation::LessEqual => Relation::GreaterEqual,
            Relation::Less => Relation::Greater,
            Relation::GreaterEqual => Relation::LessEqual,
            Relation::Greater => Relation::Less,
            Relation::Equal | Relation::Distinct => relation,
        };
        assert_eq!(
            table.intern(&scaled_left, flipped, &scaled_right).unwrap(),
            literal
        );
        let positive_left = Expression {
            terms: left
                .terms
                .iter()
                .map(|(v, c)| (*v, c.mul(&q("5/2"))))
                .collect(),
            constant: left.constant.mul(&q("5/2")),
        };
        let positive_right = Expression {
            terms: right
                .terms
                .iter()
                .map(|(v, c)| (*v, c.mul(&q("5/2"))))
                .collect(),
            constant: right.constant.mul(&q("5/2")),
        };
        assert_eq!(
            table
                .intern(&positive_left, relation, &positive_right)
                .unwrap(),
            literal
        );
        scales_shared += 2;
        for _ in 0..20 {
            let point: Vec<_> = (0..4)
                .map(|_| Rational::from((rng.small(), i64::try_from(rng.next() % 7 + 1).unwrap())))
                .collect();
            let original = holds(
                relation,
                &original_value(&left, &point),
                &original_value(&right, &point),
            );
            let normalized_left =
                normalized
                    .terms
                    .iter()
                    .fold(Rational::from(0), |sum, (variable, coefficient)| {
                        sum + independent(coefficient) * &point[usize::try_from(*variable).unwrap()]
                    });
            let normalized_truth = holds(
                normalized.relation,
                &normalized_left,
                &independent(&normalized.value),
            );
            let complement = normalized.complement();
            let opposite = holds(
                complement.relation,
                &normalized_left,
                &independent(&complement.value),
            );
            assert_eq!(original, normalized_truth);
            assert_ne!(normalized_truth, opposite);
            equal += 1;
        }
    }
    assert_eq!(equal, 2_000_000);
    assert_eq!(scales_shared, 200_000);
    assert_eq!(table.row_count(), 248);
    let elapsed = started.elapsed();
    println!("normalization atoms=100000 points=20 equal={equal} shared_rows={} scales_shared={scales_shared} seconds={}.{:09}", table.row_count(), elapsed.as_secs(), elapsed.subsec_nanos());
}

fn code_tokens(source: &str) -> Vec<String> {
    let bytes = source.as_bytes();
    let mut tokens = Vec::new();
    let mut position = 0;
    while position < bytes.len() {
        if bytes[position..].starts_with(b"//") {
            while position < bytes.len() && bytes[position] != b'\n' {
                position += 1;
            }
        } else if bytes[position..].starts_with(b"/*") {
            position += 2;
            let mut depth = 1;
            while position < bytes.len() && depth > 0 {
                if bytes[position..].starts_with(b"/*") {
                    depth += 1;
                    position += 2;
                } else if bytes[position..].starts_with(b"*/") {
                    depth -= 1;
                    position += 2;
                } else {
                    position += 1;
                }
            }
        } else if bytes[position] == b'\'' && bytes.get(position + 2) == Some(&b'\'') {
            position += 3;
        } else if bytes[position] == b'\''
            && bytes.get(position + 1) == Some(&b'\\')
            && bytes.get(position + 3) == Some(&b'\'')
        {
            position += 4;
        } else if bytes[position] == b'"' {
            position += 1;
            while position < bytes.len() {
                if bytes[position] == b'\\' {
                    position += 2;
                } else if bytes[position] == b'\'' && bytes.get(position + 2) == Some(&b'\'') {
                    position += 3;
                } else if bytes[position] == b'\''
                    && bytes.get(position + 1) == Some(&b'\\')
                    && bytes.get(position + 3) == Some(&b'\'')
                {
                    position += 4;
                } else if bytes[position] == b'"' {
                    position += 1;
                    break;
                } else {
                    position += 1;
                }
            }
        } else if bytes[position].is_ascii_alphanumeric() || bytes[position] == b'_' {
            let start = position;
            while position < bytes.len()
                && (bytes[position].is_ascii_alphanumeric() || bytes[position] == b'_')
            {
                position += 1;
            }
            tokens.push(source[start..position].to_owned());
        } else {
            position += 1;
        }
    }
    tokens
}

#[test]
fn arithmetic_sources_have_no_floating_point_or_casts() {
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("src/engine/lra");
    let mut pending = vec![root];
    let mut files = 0usize;
    let forbidden = ["as".to_owned(), ["f", "32"].concat(), ["f", "64"].concat()];
    while let Some(directory) = pending.pop() {
        for entry in std::fs::read_dir(directory).unwrap() {
            let path = entry.unwrap().path();
            if path.is_dir() {
                pending.push(path);
            } else if path.extension().is_some_and(|extension| extension == "rs") {
                let tokens = code_tokens(&std::fs::read_to_string(&path).unwrap());
                for token in &forbidden {
                    assert!(
                        !tokens.contains(token),
                        "{} contains {token}",
                        path.display()
                    );
                }
                files += 1;
            }
        }
    }
    assert_eq!(files, 16);
    assert_eq!(
        code_tokens("x as u32; // f32\n let s = \"f64\";")
            .iter()
            .filter(|token| *token == "as")
            .count(),
        1
    );
    println!("source_scan files={files} floating_point=0 casts=0");
}

/// The disequality test of a feasible check, against the model's values.
mod disequality {
    use super::super::super::delta::rational;
    use super::super::super::tests::{control, q};
    use super::super::solver::{AtomSolver, Check, DisequalityTest};
    use super::super::{AtomTable, Relation};
    use super::intern;

    #[test]
    fn a_split_disequality_the_bounds_force_is_split_again_without_a_model() {
        let mut table = AtomTable::new(1).unwrap();
        let equal = intern(&mut table, &[(0, "1")], Relation::Equal, "0");
        let lower = intern(&mut table, &[(0, "1")], Relation::GreaterEqual, "0");
        let upper = intern(&mut table, &[(0, "1")], Relation::LessEqual, "0");
        let mut solver = AtomSolver::new(table);
        solver.assert(equal.complement()).unwrap();
        let Check::SplitNeeded { clause } = solver.check(&control(), 100).unwrap() else {
            panic!("a new disequality is split");
        };
        solver.assert(lower).unwrap();
        solver.assert(upper).unwrap();
        assert_eq!(
            solver.check(&control(), 100).unwrap(),
            Check::SplitNeeded { clause }
        );
        assert_eq!(solver.table().kernel.models_computed(), 0);
    }

    /// x > 0 and x <= 1 put x at an infinitesimal above 0, so the model's value of x is its epsilon.
    fn strict_problem(disequal: Option<&str>) -> AtomSolver {
        let mut table = AtomTable::new(1).unwrap();
        let lower = intern(&mut table, &[(0, "1")], Relation::Greater, "0");
        let upper = intern(&mut table, &[(0, "1")], Relation::LessEqual, "1");
        let equal = disequal.map(|value| intern(&mut table, &[(0, "1")], Relation::Equal, value));
        let mut solver = AtomSolver::new(table);
        solver.assert(lower).unwrap();
        solver.assert(upper).unwrap();
        if let Some(equal) = equal {
            solver.assert(equal.complement()).unwrap();
            assert!(matches!(
                solver.check(&control(), 100).unwrap(),
                Check::SplitNeeded { .. }
            ));
        }
        solver
    }

    #[test]
    fn the_disequality_test_agrees_with_the_models_epsilon() {
        let mut probe = strict_problem(None);
        assert_eq!(probe.check(&control(), 100).unwrap(), Check::Feasible);
        let point = probe.model().unwrap().values[0].clone();
        assert!(point > rational(0) && point < rational(1), "{point:?}");
        let point_text = point.to_string();
        assert_eq!(q(&point_text), point);
        // 1 and 1/3 need an epsilon in range other than the model's; -1 and 2 need one out of range.
        for (value, violated) in [
            (point_text.as_str(), true),
            ("1/3", false),
            ("1", false),
            ("-1", false),
            ("2", false),
        ] {
            let mut solver = strict_problem(Some(value));
            let result = solver.check(&control(), 100).unwrap();
            assert_eq!(
                matches!(result, Check::SplitNeeded { .. }),
                violated,
                "x != {value}: {result:?}"
            );
            if !violated {
                assert_ne!(solver.model().unwrap().values[0], q(value));
            }
        }
    }

    #[test]
    fn a_retracted_disequality_is_not_tested() {
        let mut table = AtomTable::new(1).unwrap();
        let equal = intern(&mut table, &[(0, "1")], Relation::Equal, "0");
        let mut solver = AtomSolver::new(table);
        solver.push();
        solver.assert(equal.complement()).unwrap();
        assert!(matches!(
            solver.check(&control(), 100).unwrap(),
            Check::SplitNeeded { .. }
        ));
        solver.pop(1).unwrap();
        assert_eq!(solver.check(&control(), 100).unwrap(), Check::Feasible);
        assert_eq!(solver.model().unwrap().values[0], q("0"));
    }

    fn split_only(solver: &mut AtomSolver) -> Check {
        solver
            .check_with(&control(), 100, DisequalityTest::SplitOnly)
            .unwrap()
    }

    #[test]
    fn below_final_effort_a_split_disequality_is_left_to_its_branches() {
        let mut table = AtomTable::new(1).unwrap();
        let equal = intern(&mut table, &[(0, "1")], Relation::Equal, "0");
        let lower = intern(&mut table, &[(0, "1")], Relation::GreaterEqual, "0");
        let upper = intern(&mut table, &[(0, "1")], Relation::LessEqual, "0");
        let mut solver = AtomSolver::new(table);
        solver.assert(equal.complement()).unwrap();
        let Check::SplitNeeded { clause } = split_only(&mut solver) else {
            panic!("a new disequality is split below final effort");
        };
        solver.assert(lower).unwrap();
        solver.assert(upper).unwrap();
        assert_eq!(split_only(&mut solver), Check::Feasible);
        assert_eq!(
            solver.check(&control(), 100).unwrap(),
            Check::SplitNeeded { clause }
        );
    }

    #[test]
    fn a_disequality_asserted_after_a_feasible_check_is_split_below_final_effort() {
        let mut table = AtomTable::new(2).unwrap();
        let bound = intern(&mut table, &[(0, "1")], Relation::GreaterEqual, "1");
        let equal = intern(&mut table, &[(1, "1")], Relation::Equal, "2");
        let mut solver = AtomSolver::new(table);
        solver.assert(bound).unwrap();
        assert_eq!(split_only(&mut solver), Check::Feasible);
        solver.assert(equal.complement()).unwrap();
        let Check::SplitNeeded { clause } = split_only(&mut solver) else {
            panic!("the new disequality is split");
        };
        assert!(clause.contains(&equal));
        assert_eq!(split_only(&mut solver), Check::Feasible);
    }

    #[test]
    fn lazy_disequalities_split_only_where_the_model_takes_the_excluded_value() {
        let mut table = AtomTable::new(1).unwrap();
        let equal = intern(&mut table, &[(0, "1")], Relation::Equal, "0");
        let lower = intern(&mut table, &[(0, "1")], Relation::GreaterEqual, "0");
        let upper = intern(&mut table, &[(0, "1")], Relation::LessEqual, "0");
        let away = intern(&mut table, &[(0, "1")], Relation::GreaterEqual, "1");
        for lazy in [false, true] {
            let mut solver = AtomSolver::new(table.clone());
            if lazy {
                solver.split_disequalities_lazily();
            }
            solver.assert(away).unwrap();
            solver.assert(equal.complement()).unwrap();
            assert_eq!(
                matches!(split_only(&mut solver), Check::SplitNeeded { .. }),
                !lazy
            );
            if lazy {
                assert_eq!(solver.check(&control(), 100).unwrap(), Check::Feasible);
                assert_ne!(solver.model().unwrap().values[0], q("0"));
            }
        }
        let mut solver = AtomSolver::new(table);
        solver.split_disequalities_lazily();
        solver.assert(equal.complement()).unwrap();
        solver.assert(lower).unwrap();
        solver.assert(upper).unwrap();
        assert_eq!(split_only(&mut solver), Check::Feasible);
        let Check::SplitNeeded { clause } = solver.check(&control(), 100).unwrap() else {
            panic!("the model takes the excluded value");
        };
        assert!(clause.contains(&equal));
    }

    #[test]
    fn a_retracted_disequality_is_not_split_below_final_effort() {
        let mut table = AtomTable::new(1).unwrap();
        let equal = intern(&mut table, &[(0, "1")], Relation::Equal, "0");
        let mut solver = AtomSolver::new(table);
        solver.push();
        solver.assert(equal.complement()).unwrap();
        solver.pop(1).unwrap();
        assert_eq!(split_only(&mut solver), Check::Feasible);
        solver.assert(equal.complement()).unwrap();
        assert!(matches!(split_only(&mut solver), Check::SplitNeeded { .. }));
    }
}

#[test]
fn root_append_preserves_original_atoms_and_pivoted_rows() {
    let mut table = AtomTable::new(2).unwrap();
    let a = intern(&mut table, &[(0, "1"), (1, "1")], Relation::Equal, "1");
    let mut solver = AtomSolver::new(table);
    solver.assert(a).unwrap();
    assert!(matches!(
        solver.check(&control(), usize::MAX).unwrap(),
        Check::Feasible
    ));
    let b = solver
        .intern_root(
            &expression(&[(0, "1"), (1, "-1")], "0"),
            Relation::Equal,
            &Expression::zero(),
        )
        .unwrap();
    assert_eq!(
        solver
            .intern_root(
                &expression(&[(0, "1"), (1, "1")], "0"),
                Relation::Equal,
                &expression(&[], "1")
            )
            .unwrap(),
        a
    );
    solver.assert(b).unwrap();
    assert!(matches!(
        solver.check(&control(), usize::MAX).unwrap(),
        Check::Feasible
    ));
    let point = solver.model().unwrap();
    assert_eq!(point.values[0], point.values[1]);
}

#[test]
#[should_panic]
fn appending_an_arithmetic_atom_above_root_is_refused() {
    let mut solver = AtomSolver::new(AtomTable::new(1).unwrap());
    solver.push();
    let _ = solver.intern_root(
        &expression(&[(0, "1")], "0"),
        Relation::Equal,
        &Expression::zero(),
    );
}

#[cfg(not(feature = "certify"))]
#[test]
fn path_propagation_preserves_strictness_and_conditional_reasons() {
    let mut table = AtomTable::new(3).unwrap();
    let first = intern(&mut table, &[(0, "1"), (1, "-1")], Relation::LessEqual, "1");
    let second = intern(&mut table, &[(1, "1"), (2, "-1")], Relation::Less, "2");
    let target = intern(&mut table, &[(0, "1"), (2, "-1")], Relation::Less, "3");
    let too_strong = intern(&mut table, &[(0, "1"), (2, "-1")], Relation::LessEqual, "2");
    let mut solver = AtomSolver::new(table);
    solver.enable_difference(&control()).unwrap();
    solver.assert(first).unwrap();
    solver.assert(second).unwrap();
    assert_eq!(solver.check(&control(), 1000).unwrap(), Check::Feasible);
    let proposals = solver.path_propagations(&control()).unwrap();
    assert!(proposals.iter().any(|(literal, _)| *literal == target));
    assert!(!proposals.iter().any(|(literal, _)| *literal == too_strong));
    for (literal, premises) in proposals {
        assert!(premises
            .iter()
            .all(|premise| solver.asserted().contains(premise)));
        let mut conditional = AtomSolver::new(solver.table().clone());
        for premise in premises {
            conditional.assert(premise).unwrap();
        }
        conditional.assert(literal.complement()).unwrap();
        let Check::Conflict { explanation, .. } = conditional.check(&control(), 1000).unwrap()
        else {
            panic!("path implication must refute its negation");
        };
        assert!(accepts(&conditional, &explanation));
    }
}

#[cfg(not(feature = "certify"))]
#[test]
fn path_propagation_equality_requires_both_paths_and_pop_removes_premises() {
    let mut table = AtomTable::new(3).unwrap();
    let a = intern(&mut table, &[(0, "1"), (1, "-1")], Relation::Equal, "1");
    let b = intern(&mut table, &[(1, "1"), (2, "-1")], Relation::Equal, "2");
    let target = intern(&mut table, &[(0, "1"), (2, "-1")], Relation::Equal, "3");
    let mut solver = AtomSolver::new(table);
    solver.enable_difference(&control()).unwrap();
    solver.assert(a).unwrap();
    solver.push();
    solver.assert(b).unwrap();
    assert_eq!(solver.check(&control(), 1000).unwrap(), Check::Feasible);
    let proposals = solver.path_propagations(&control()).unwrap();
    let reason = proposals
        .iter()
        .find(|(literal, _)| *literal == target)
        .unwrap()
        .1
        .clone();
    assert_eq!(
        reason
            .into_iter()
            .collect::<std::collections::BTreeSet<_>>(),
        [a, b].into_iter().collect()
    );
    solver.pop(1).unwrap();
    assert_eq!(solver.check(&control(), 1000).unwrap(), Check::Feasible);
    assert!(!solver
        .path_propagations(&control())
        .unwrap()
        .iter()
        .any(|(literal, _)| *literal == target));
}

#[cfg(not(feature = "certify"))]
#[test]
fn path_propagation_negated_strict_and_zero_node_targets_have_sufficient_premises() {
    for unary in [false, true] {
        let mut table = AtomTable::new(3).unwrap();
        let first = intern(
            &mut table,
            &[(0, "1"), (1, "-1")],
            Relation::GreaterEqual,
            "1",
        );
        let second_terms = if unary {
            vec![(1, "1")]
        } else {
            vec![(1, "1"), (2, "-1")]
        };
        let target_terms = if unary {
            vec![(0, "1")]
        } else {
            vec![(0, "1"), (2, "-1")]
        };
        let second = intern(&mut table, &second_terms, Relation::Greater, "2");
        let target = intern(&mut table, &target_terms, Relation::Greater, "3");
        assert!(!target.positive());
        let mut solver = AtomSolver::new(table);
        solver.enable_difference(&control()).unwrap();
        solver.assert(first).unwrap();
        solver.assert(second).unwrap();
        assert_eq!(solver.check(&control(), 1000).unwrap(), Check::Feasible);
        let proposals = solver.path_propagations(&control()).unwrap();
        let (_, premises) = proposals
            .iter()
            .find(|(literal, _)| *literal == target)
            .expect("strict target proposal");
        assert_eq!(
            premises
                .iter()
                .copied()
                .collect::<std::collections::BTreeSet<_>>(),
            [first, second].into_iter().collect()
        );
        let mut conditional = AtomSolver::new(solver.table().clone());
        for &premise in premises {
            conditional.assert(premise).unwrap();
        }
        conditional.assert(target.complement()).unwrap();
        let Check::Conflict { explanation, .. } = conditional.check(&control(), 1000).unwrap()
        else {
            panic!("stated premises must imply the proposal");
        };
        assert!(accepts(&conditional, &explanation));
    }
}
