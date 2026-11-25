use crate::check_control::{CheckControl, StopReason};
use crate::query::{CancellationToken, CheckLimits, QuerySnapshot};
use crate::session::Session;
use crate::term::{Declaration, Sort, Term};

use super::*;
use crate::certify::candidate::{CandidateBuilder, FunctionRow, ValueRef};
use crate::certify::qf_uf::CandidateError as GroundCandidateError;

struct CoveredBuilder {
    builder: CandidateBuilder,
    coverage: DomainCoverage,
}

impl CoveredBuilder {
    fn new(snapshot: &QuerySnapshot) -> Result<Self, crate::certify::CheckBindingError> {
        Ok(Self {
            builder: CandidateBuilder::new(snapshot)?,
            coverage: DomainCoverage::FiniteUniverse,
        })
    }

    fn coverage(&mut self, coverage: DomainCoverage) {
        self.coverage = coverage;
    }

    fn finish(self) -> CandidateEnvelope {
        CandidateEnvelope::new(self.builder.finish(), self.coverage)
    }
}

impl std::ops::Deref for CoveredBuilder {
    type Target = CandidateBuilder;
    fn deref(&self) -> &Self::Target {
        &self.builder
    }
}

impl std::ops::DerefMut for CoveredBuilder {
    fn deref_mut(&mut self) -> &mut Self::Target {
        &mut self.builder
    }
}

fn rejection(error: impl Into<CandidateError>) -> CertifierFailure {
    CertifierFailure::Rejected(error.into())
}

fn check(
    snapshot: &QuerySnapshot,
    candidate: CandidateEnvelope,
) -> Result<Certification, CertifierFailure> {
    check_finite_ground(snapshot, candidate, &CheckControl::new(snapshot.limits()))
}

fn bool_builder(snapshot: &QuerySnapshot) -> (CoveredBuilder, ValueRef, ValueRef) {
    let mut builder = CoveredBuilder::new(snapshot).unwrap();
    let false_value = builder.value(ExactValue::Bool(false));
    let true_value = builder.value(ExactValue::Bool(true));
    (builder, false_value, true_value)
}

fn empty_snapshot() -> QuerySnapshot {
    Session::new()
        .prepare_query(&[], CheckLimits::default())
        .unwrap()
}

fn structural_rule<E: Into<CandidateError>>(
    snapshot: &QuerySnapshot,
    build: impl Fn() -> (CoveredBuilder, E),
) {
    let (builder, expected) = build();
    assert_eq!(
        check(snapshot, builder.finish()).unwrap_err(),
        rejection(expected)
    );
    for (coverage, reason) in [
        (
            DomainCoverage::Observed,
            CertifierIncomplete::ObservedDomains,
        ),
        (
            DomainCoverage::UnresolvedNonFinite,
            CertifierIncomplete::UnresolvedNonFiniteDomains,
        ),
    ] {
        let (mut builder, _) = build();
        builder.coverage(coverage);
        assert!(
            matches!(check(snapshot, builder.finish()), Ok(Certification::Incomplete(actual)) if actual == reason)
        );
    }
}

struct Universe {
    snapshot: QuerySnapshot,
    sort: Sort,
    function: Declaration,
}

impl Universe {
    fn new() -> Self {
        let mut session = Session::new();
        let sort = session.declare_sort("U").unwrap();
        let function = session.declare("f", &[sort], sort).unwrap();
        let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
        Self {
            snapshot,
            sort,
            function,
        }
    }

    fn builder(&self) -> (CoveredBuilder, ValueRef, ValueRef) {
        let (mut builder, _, _) = bool_builder(&self.snapshot);
        let u0 = builder.value(ExactValue::Uninterpreted {
            sort: self.sort,
            ordinal: 0,
        });
        let u1 = builder.value(ExactValue::Uninterpreted {
            sort: self.sort,
            ordinal: 1,
        });
        (builder, u0, u1)
    }

    fn total(&self) -> CoveredBuilder {
        let (mut builder, u0, u1) = self.builder();
        builder.domain(self.sort, vec![u0, u1]);
        builder.interpretation(self.function, Some(u0), vec![]);
        builder
    }
}

#[test]
fn finite_universe_is_chosen_and_observed_values_are_partial() {
    let universe = Universe::new();
    for coverage in [
        DomainCoverage::FiniteUniverse,
        DomainCoverage::Observed,
        DomainCoverage::UnresolvedNonFinite,
    ] {
        let mut builder = universe.total();
        builder.coverage(coverage);
        let candidate = builder.finish();
        assert_eq!(candidate.coverage(), coverage);
        let result = check(&universe.snapshot, candidate).unwrap();
        match coverage {
            DomainCoverage::FiniteUniverse => {
                assert!(matches!(result, Certification::Certified(_)))
            }
            DomainCoverage::Observed => assert!(matches!(
                result,
                Certification::Incomplete(CertifierIncomplete::ObservedDomains)
            )),
            DomainCoverage::UnresolvedNonFinite => assert!(matches!(
                result,
                Certification::Incomplete(CertifierIncomplete::UnresolvedNonFiniteDomains)
            )),
        }
    }
    assert_eq!(
        universe.total().finish().coverage(),
        DomainCoverage::FiniteUniverse
    );
}

#[test]
fn boolean_universe_contains_both_intrinsic_values() {
    let snapshot = empty_snapshot();
    assert!(matches!(
        check(&snapshot, bool_builder(&snapshot).0.finish()),
        Ok(Certification::Certified(_))
    ));
    for present in [false, true] {
        structural_rule(&snapshot, || {
            let mut builder = CoveredBuilder::new(&snapshot).unwrap();
            builder.value(ExactValue::Bool(present));
            (builder, GroundCandidateError::MissingBooleanValue(!present))
        });
    }
}

#[test]
fn empty_boolean_universe_is_malformed() {
    let snapshot = empty_snapshot();
    structural_rule(&snapshot, || {
        (
            CoveredBuilder::new(&snapshot).unwrap(),
            GroundCandidateError::MissingBooleanValue(false),
        )
    });
}

#[test]
fn duplicate_boolean_value_is_malformed() {
    let snapshot = empty_snapshot();
    structural_rule(&snapshot, || {
        let (mut builder, _, _) = bool_builder(&snapshot);
        let duplicate = builder.value(ExactValue::Bool(true));
        (
            builder,
            GroundCandidateError::DuplicateExactValue(duplicate),
        )
    });
}

#[test]
fn boolean_sort_cannot_contain_an_uninterpreted_value() {
    let snapshot = empty_snapshot();
    structural_rule(&snapshot, || {
        let (mut builder, _, _) = bool_builder(&snapshot);
        builder.value(ExactValue::Uninterpreted {
            sort: snapshot.bool_sort(),
            ordinal: 0,
        });
        (
            builder,
            GroundCandidateError::UnknownValueSort(snapshot.bool_sort()),
        )
    });
}

#[test]
fn empty_finite_universe_is_malformed() {
    let mut session = Session::new();
    let sort = session.declare_sort("U").unwrap();
    let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
    structural_rule(&snapshot, || {
        let (mut builder, _, _) = bool_builder(&snapshot);
        builder.domain(sort, vec![]);
        (builder, GroundCandidateError::EmptyDomain(sort))
    });
}

#[test]
fn duplicate_universe_member_is_malformed() {
    let universe = Universe::new();
    structural_rule(&universe.snapshot, || {
        let (mut builder, u0, u1) = universe.builder();
        builder.domain(universe.sort, vec![u0, u0, u1]);
        builder.interpretation(universe.function, Some(u0), vec![]);
        (
            builder,
            GroundCandidateError::DuplicateDomainMember(universe.sort),
        )
    });
}

#[test]
fn unsorted_universe_is_malformed() {
    let universe = Universe::new();
    structural_rule(&universe.snapshot, || {
        let (mut builder, u0, u1) = universe.builder();
        builder.domain(universe.sort, vec![u1, u0]);
        builder.interpretation(universe.function, Some(u0), vec![]);
        (builder, CandidateError::UnsortedDomain(universe.sort))
    });
}

#[test]
fn universe_order_uses_ordinals_instead_of_value_table_slots() {
    let universe = Universe::new();
    let (mut builder, _, _) = bool_builder(&universe.snapshot);
    let u1 = builder.value(ExactValue::Uninterpreted {
        sort: universe.sort,
        ordinal: 7,
    });
    let u0 = builder.value(ExactValue::Uninterpreted {
        sort: universe.sort,
        ordinal: 3,
    });
    builder.domain(universe.sort, vec![u0, u1]);
    builder.interpretation(
        universe.function,
        Some(u1),
        vec![FunctionRow::new(vec![u0], u1)],
    );
    assert!(matches!(
        check(&universe.snapshot, builder.finish()),
        Ok(Certification::Certified(_))
    ));
}

#[test]
fn missing_domain_is_malformed() {
    let mut session = Session::new();
    let sort = session.declare_sort("U").unwrap();
    let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
    structural_rule(&snapshot, || {
        (
            bool_builder(&snapshot).0,
            GroundCandidateError::MissingDomain(sort),
        )
    });
}

#[test]
fn duplicate_domain_is_malformed() {
    let universe = Universe::new();
    structural_rule(&universe.snapshot, || {
        let (mut builder, u0, u1) = universe.builder();
        builder.domain(universe.sort, vec![u0, u1]);
        builder.domain(universe.sort, vec![u0, u1]);
        builder.interpretation(universe.function, Some(u0), vec![]);
        (
            builder,
            GroundCandidateError::DuplicateDomain(universe.sort),
        )
    });
}

#[test]
fn extra_domain_is_malformed() {
    let universe = Universe::new();
    let alien = Session::new().declare_sort("Other").unwrap();
    structural_rule(&universe.snapshot, || {
        let mut builder = universe.total();
        builder.domain(alien, vec![]);
        (builder, GroundCandidateError::ExtraDomain(alien))
    });
}

#[test]
fn universe_member_has_its_declared_sort() {
    let universe = Universe::new();
    structural_rule(&universe.snapshot, || {
        let (mut builder, false_value, _) = bool_builder(&universe.snapshot);
        builder.domain(universe.sort, vec![false_value]);
        (
            builder,
            GroundCandidateError::WrongValueSort {
                expected: universe.sort,
                actual: universe.snapshot.bool_sort(),
            },
        )
    });
}

#[test]
fn duplicate_exact_uninterpreted_value_is_malformed() {
    let universe = Universe::new();
    structural_rule(&universe.snapshot, || {
        let mut builder = universe.total();
        let duplicate = builder.value(ExactValue::Uninterpreted {
            sort: universe.sort,
            ordinal: 0,
        });
        (
            builder,
            GroundCandidateError::DuplicateExactValue(duplicate),
        )
    });
}

#[test]
fn every_value_belongs_to_a_live_sort() {
    let universe = Universe::new();
    let alien = Session::new().declare_sort("Other").unwrap();
    structural_rule(&universe.snapshot, || {
        let mut builder = universe.total();
        builder.value(ExactValue::Uninterpreted {
            sort: alien,
            ordinal: 0,
        });
        (builder, GroundCandidateError::UnknownValueSort(alien))
    });
}

#[test]
fn every_value_is_in_its_universe() {
    let universe = Universe::new();
    structural_rule(&universe.snapshot, || {
        let (mut builder, u0, u1) = universe.builder();
        builder.domain(universe.sort, vec![u0]);
        builder.interpretation(universe.function, Some(u0), vec![]);
        (builder, GroundCandidateError::ValueOutsideDomain(u1))
    });
}

#[test]
fn function_table_cannot_leave_the_universe() {
    let universe = Universe::new();
    for outside_argument in [false, true] {
        structural_rule(&universe.snapshot, || {
            let (mut builder, u0, u1) = universe.builder();
            builder.domain(universe.sort, vec![u0]);
            let row = if outside_argument {
                FunctionRow::new(vec![u1], u0)
            } else {
                FunctionRow::new(vec![u0], u1)
            };
            builder.interpretation(universe.function, Some(u0), vec![row]);
            (builder, GroundCandidateError::ValueOutsideDomain(u1))
        });
    }
}

#[test]
fn function_default_cannot_leave_the_universe() {
    let universe = Universe::new();
    structural_rule(&universe.snapshot, || {
        let (mut builder, u0, u1) = universe.builder();
        builder.domain(universe.sort, vec![u0]);
        builder.interpretation(universe.function, Some(u1), vec![]);
        (builder, GroundCandidateError::ValueOutsideDomain(u1))
    });
}

#[test]
fn sparse_tables_are_total_through_the_checked_default() {
    let universe = Universe::new();
    let (mut builder, u0, u1) = universe.builder();
    builder.domain(universe.sort, vec![u0, u1]);
    builder.interpretation(
        universe.function,
        Some(u1),
        vec![FunctionRow::new(vec![u0], u0)],
    );
    assert!(matches!(
        check(&universe.snapshot, builder.finish()),
        Ok(Certification::Certified(_))
    ));
}

#[test]
fn missing_default_is_malformed_even_when_rows_cover_every_argument() {
    let universe = Universe::new();
    structural_rule(&universe.snapshot, || {
        let (mut builder, u0, u1) = universe.builder();
        builder.domain(universe.sort, vec![u0, u1]);
        builder.interpretation(
            universe.function,
            None,
            vec![
                FunctionRow::new(vec![u0], u0),
                FunctionRow::new(vec![u1], u1),
            ],
        );
        (
            builder,
            GroundCandidateError::MissingDefault(universe.function),
        )
    });
}

#[test]
fn missing_declaration_is_malformed() {
    let universe = Universe::new();
    structural_rule(&universe.snapshot, || {
        let (mut builder, u0, u1) = universe.builder();
        builder.domain(universe.sort, vec![u0, u1]);
        (
            builder,
            GroundCandidateError::MissingDeclarationValue(universe.function),
        )
    });
}

#[test]
fn duplicate_declaration_is_malformed() {
    let universe = Universe::new();
    structural_rule(&universe.snapshot, || {
        let (mut builder, u0, u1) = universe.builder();
        builder.domain(universe.sort, vec![u0, u1]);
        builder.interpretation(universe.function, Some(u0), vec![]);
        builder.interpretation(universe.function, Some(u0), vec![]);
        (
            builder,
            GroundCandidateError::DuplicateDeclaration(universe.function),
        )
    });
}

#[test]
fn extra_declaration_is_malformed() {
    let universe = Universe::new();
    let mut foreign_session = Session::new();
    let alien = foreign_session
        .declare("g", &[], foreign_session.bool_sort())
        .unwrap();
    structural_rule(&universe.snapshot, || {
        let (mut builder, u0, u1) = universe.builder();
        builder.domain(universe.sort, vec![u0, u1]);
        builder.interpretation(universe.function, Some(u0), vec![]);
        builder.interpretation(alien, Some(u0), vec![]);
        (builder, GroundCandidateError::ExtraDeclaration(alien))
    });
}

#[test]
fn function_row_arity_matches_the_declaration() {
    let universe = Universe::new();
    structural_rule(&universe.snapshot, || {
        let (mut builder, u0, u1) = universe.builder();
        builder.domain(universe.sort, vec![u0, u1]);
        builder.interpretation(
            universe.function,
            Some(u0),
            vec![FunctionRow::new(vec![], u0)],
        );
        (
            builder,
            GroundCandidateError::WrongArity {
                declaration: universe.function,
                expected: 1,
                actual: 0,
            },
        )
    });
}

#[test]
fn function_row_arguments_have_the_declared_sorts() {
    let universe = Universe::new();
    structural_rule(&universe.snapshot, || {
        let (mut builder, wrong, _) = bool_builder(&universe.snapshot);
        let u0 = builder.value(ExactValue::Uninterpreted {
            sort: universe.sort,
            ordinal: 0,
        });
        builder.domain(universe.sort, vec![u0]);
        builder.interpretation(
            universe.function,
            Some(u0),
            vec![FunctionRow::new(vec![wrong], u0)],
        );
        (
            builder,
            GroundCandidateError::WrongValueSort {
                expected: universe.sort,
                actual: universe.snapshot.bool_sort(),
            },
        )
    });
}

#[test]
fn function_row_results_have_the_declared_sort() {
    let universe = Universe::new();
    structural_rule(&universe.snapshot, || {
        let (mut builder, wrong, _) = bool_builder(&universe.snapshot);
        let u0 = builder.value(ExactValue::Uninterpreted {
            sort: universe.sort,
            ordinal: 0,
        });
        builder.domain(universe.sort, vec![u0]);
        builder.interpretation(
            universe.function,
            Some(u0),
            vec![FunctionRow::new(vec![u0], wrong)],
        );
        (
            builder,
            GroundCandidateError::WrongValueSort {
                expected: universe.sort,
                actual: universe.snapshot.bool_sort(),
            },
        )
    });
}

#[test]
fn function_defaults_have_the_declared_sort() {
    let universe = Universe::new();
    structural_rule(&universe.snapshot, || {
        let (mut builder, wrong, _) = bool_builder(&universe.snapshot);
        let u0 = builder.value(ExactValue::Uninterpreted {
            sort: universe.sort,
            ordinal: 0,
        });
        builder.domain(universe.sort, vec![u0]);
        builder.interpretation(universe.function, Some(wrong), vec![]);
        (
            builder,
            GroundCandidateError::WrongValueSort {
                expected: universe.sort,
                actual: universe.snapshot.bool_sort(),
            },
        )
    });
}

#[test]
fn duplicate_function_rows_are_malformed() {
    let universe = Universe::new();
    for conflicting in [false, true] {
        structural_rule(&universe.snapshot, || {
            let (mut builder, u0, u1) = universe.builder();
            builder.domain(universe.sort, vec![u0, u1]);
            builder.interpretation(
                universe.function,
                Some(u0),
                vec![
                    FunctionRow::new(vec![u0], u0),
                    FunctionRow::new(vec![u0], if conflicting { u1 } else { u0 }),
                ],
            );
            (
                builder,
                GroundCandidateError::InconsistentFunctionTable(universe.function),
            )
        });
    }
}

#[test]
fn foreign_values_are_rejected_at_every_interpretation_position() {
    let universe = Universe::new();
    let (_, alien, _) = universe.builder();
    for position in 0..4 {
        structural_rule(&universe.snapshot, || {
            let (mut builder, u0, u1) = universe.builder();
            builder.domain(
                universe.sort,
                if position == 0 {
                    vec![alien]
                } else {
                    vec![u0, u1]
                },
            );
            builder.interpretation(
                universe.function,
                Some(if position == 1 { alien } else { u0 }),
                vec![FunctionRow::new(
                    vec![if position == 2 { alien } else { u0 }],
                    if position == 3 { alien } else { u0 },
                )],
            );
            (builder, GroundCandidateError::AlienAbstractValue(alien))
        });
    }
}

#[test]
fn wrong_capture_is_rejected_even_for_partial_coverage() {
    let first = empty_snapshot();
    let second = empty_snapshot();
    for coverage in [
        DomainCoverage::FiniteUniverse,
        DomainCoverage::Observed,
        DomainCoverage::UnresolvedNonFinite,
    ] {
        let (mut builder, _, _) = bool_builder(&first);
        builder.coverage(coverage);
        assert_eq!(
            check(&second, builder.finish()).unwrap_err(),
            rejection(GroundCandidateError::WrongCapture)
        );
    }
}

#[test]
fn cancelled_structure_validation_preserves_the_stop_reason() {
    let token = CancellationToken::new();
    token.cancel();
    let snapshot = Session::new()
        .prepare_query(
            &[],
            CheckLimits {
                cancellation: Some(token),
                ..CheckLimits::default()
            },
        )
        .unwrap();
    for coverage in [
        DomainCoverage::FiniteUniverse,
        DomainCoverage::Observed,
        DomainCoverage::UnresolvedNonFinite,
    ] {
        let (mut builder, _, _) = bool_builder(&snapshot);
        builder.coverage(coverage);
        assert_eq!(
            check(&snapshot, builder.finish()).unwrap_err(),
            CertifierFailure::Stopped(StopReason::Cancelled)
        );
    }
}

fn reconstructed(
    builder: &mut CoveredBuilder,
    snapshot: &QuerySnapshot,
    term: Term,
    value: ValueRef,
) {
    builder.reconstructed_term(snapshot.term_table().find(term).unwrap(), value);
}

#[test]
fn every_original_assertion_is_required_and_false_keeps_its_occurrence() {
    let mut session = Session::new();
    let true_term = session.bool_const(true).unwrap();
    let false_term = session.bool_const(false).unwrap();
    session.assert(true_term, None).unwrap();
    session.assert(true_term, None).unwrap();
    let false_id = session.assert(false_term, None).unwrap();
    let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
    let (mut builder, false_value, true_value) = bool_builder(&snapshot);
    reconstructed(&mut builder, &snapshot, true_term, true_value);
    reconstructed(&mut builder, &snapshot, false_term, false_value);
    let candidate = builder.finish();
    let control = CheckControl::new(snapshot.limits());
    let mut poller = Poller::new(&control);
    let CandidateStructure::Complete(checked) =
        validate_structure(&snapshot, &candidate, &mut poller).unwrap()
    else {
        panic!("expected a complete structure")
    };
    let result =
        evaluate_ground_originals(&snapshot, candidate.candidate(), &checked, &mut poller).unwrap();
    assert_eq!(
        result,
        ObligationResult::False {
            occurrence: InputOccurrence::Assertion(false_id),
            explanation: FalseExplanation::GroundOriginal(false_term),
        }
    );
    assert_eq!(
        result.require_satisfied().unwrap_err(),
        rejection(GroundCandidateError::FalseAssertion(false_id))
    );
    assert_eq!(
        check(&snapshot, candidate).unwrap_err(),
        rejection(GroundCandidateError::FalseAssertion(false_id))
    );
}

#[test]
fn ordered_repeated_assumptions_require_each_polarity() {
    let mut session = Session::new();
    let p = session.declare("p", &[], session.bool_sort()).unwrap();
    let term = session.apply(p, &[]).unwrap();
    let negated = session
        .construct(crate::term::Operator::Not, &[term])
        .unwrap();
    let snapshot = session
        .prepare_query(&[term, term, negated], CheckLimits::default())
        .unwrap();
    let (mut builder, false_value, true_value) = bool_builder(&snapshot);
    builder.interpretation(p, Some(true_value), vec![]);
    reconstructed(&mut builder, &snapshot, term, true_value);
    reconstructed(&mut builder, &snapshot, negated, false_value);
    let candidate = builder.finish();
    let control = CheckControl::new(snapshot.limits());
    let mut poller = Poller::new(&control);
    let CandidateStructure::Complete(checked) =
        validate_structure(&snapshot, &candidate, &mut poller).unwrap()
    else {
        panic!("expected a complete structure")
    };
    let result =
        evaluate_ground_originals(&snapshot, candidate.candidate(), &checked, &mut poller).unwrap();
    assert_eq!(
        result,
        ObligationResult::False {
            occurrence: InputOccurrence::Assumption(2),
            explanation: FalseExplanation::GroundOriginal(negated),
        }
    );
    assert_eq!(
        check(&snapshot, candidate).unwrap_err(),
        rejection(GroundCandidateError::FalseAssumption(2))
    );
}

#[test]
fn satisfied_originals_produce_the_opaque_handle() {
    let mut session = Session::new();
    let p = session.declare("p", &[], session.bool_sort()).unwrap();
    let term = session.apply(p, &[]).unwrap();
    session.assert(term, None).unwrap();
    session.assert(term, None).unwrap();
    let snapshot = session
        .prepare_query(&[term, term], CheckLimits::default())
        .unwrap();
    let (mut builder, _, true_value) = bool_builder(&snapshot);
    builder.interpretation(p, Some(true_value), vec![]);
    reconstructed(&mut builder, &snapshot, term, true_value);
    let Certification::Certified(certified) = check(&snapshot, builder.finish()).unwrap() else {
        panic!("expected certification")
    };
    assert_eq!(
        certified.exact_value(true_value),
        Some(&ExactValue::Bool(true))
    );
    assert_eq!(ObligationResult::Satisfied.require_satisfied(), Ok(None));
}

#[test]
fn unresolved_obligation_never_counts_as_satisfied() {
    for reason in [
        CertifierIncomplete::ObservedDomains,
        CertifierIncomplete::UnresolvedNonFiniteDomains,
    ] {
        assert_eq!(
            ObligationResult::Unresolved(reason).require_satisfied(),
            Ok(Some(reason))
        );
    }
}

#[test]
fn ground_reconstruction_errors_remain_rejections() {
    let mut session = Session::new();
    let term = session.bool_const(true).unwrap();
    session.assert(term, None).unwrap();
    let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
    let (mut builder, false_value, _) = bool_builder(&snapshot);
    reconstructed(&mut builder, &snapshot, term, false_value);
    assert_eq!(
        check(&snapshot, builder.finish()).unwrap_err(),
        rejection(GroundCandidateError::InconsistentTermValue(term))
    );
    structural_rule(&snapshot, || {
        (
            bool_builder(&snapshot).0,
            GroundCandidateError::MissingTermValue(term),
        )
    });
}

#[test]
fn default_qf_uf_candidates_keep_their_ground_meaning() {
    let mut session = Session::new();
    let term = session.bool_const(true).unwrap();
    session.assert(term, None).unwrap();
    let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
    let mut builder = CandidateBuilder::new(&snapshot).unwrap();
    let value = builder.value(ExactValue::Bool(true));
    builder.reconstructed_term(snapshot.term_table().find(term).unwrap(), value);
    let candidate = CandidateEnvelope::finite(builder.finish());
    assert_eq!(candidate.coverage(), DomainCoverage::FiniteUniverse);
    assert!(matches!(
        qf_uf::check_qf_uf(
            &snapshot,
            candidate.into_candidate(),
            &CheckControl::new(snapshot.limits())
        ),
        Ok(qf_uf::Certification::Certified(_))
    ));
}

#[test]
fn an_owned_value_reference_must_resolve_to_a_value() {
    let universe = Universe::new();
    for (coverage, reason) in [
        (DomainCoverage::FiniteUniverse, None),
        (
            DomainCoverage::Observed,
            Some(CertifierIncomplete::ObservedDomains),
        ),
        (
            DomainCoverage::UnresolvedNonFinite,
            Some(CertifierIncomplete::UnresolvedNonFiniteDomains),
        ),
    ] {
        let mut builder = universe.total();
        builder.coverage(coverage);
        let mut candidate = builder.finish();
        let missing = ValueRef::at(candidate.candidate(), candidate.candidate().values().len());
        candidate.replace_default_for_test(0, missing);
        match reason {
            None => assert_eq!(
                check(&universe.snapshot, candidate).unwrap_err(),
                rejection(GroundCandidateError::UnknownValue(missing))
            ),
            Some(reason) => assert!(
                matches!(check(&universe.snapshot, candidate), Ok(Certification::Incomplete(actual)) if actual == reason)
            ),
        }
    }
}

#[test]
fn foreign_boolean_default_cannot_use_matching_local_value() {
    let mut session = Session::new();
    let declaration = session.declare("p", &[], session.bool_sort()).unwrap();
    let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
    let (_, _, foreign_true) = bool_builder(&snapshot);
    structural_rule(&snapshot, || {
        let (mut builder, _, local_true) = bool_builder(&snapshot);
        assert_eq!(foreign_true.index(), local_true.index());
        builder.interpretation(declaration, Some(foreign_true), vec![]);
        (
            builder,
            GroundCandidateError::AlienAbstractValue(foreign_true),
        )
    });
}

#[test]
fn ground_failures_preserve_error_and_stop_classification() {
    for error in [
        GroundCandidateError::WrongCapture,
        GroundCandidateError::MissingBooleanValue(false),
    ] {
        let expected = CandidateError::Ground(error);
        assert_eq!(CandidateError::from(error), expected);
        assert_eq!(
            CertifierFailure::from(error),
            CertifierFailure::Rejected(expected)
        );
        assert_eq!(
            CertifierFailure::from(qf_uf::CertifierFailure::Rejected(error)),
            CertifierFailure::Rejected(expected)
        );
    }
    for reason in [StopReason::Cancelled, StopReason::TimedOut] {
        assert_eq!(
            CertifierFailure::from(qf_uf::CertifierFailure::Stopped(reason)),
            CertifierFailure::Stopped(reason)
        );
    }
}

#[test]
fn every_unused_sort_and_function_has_a_closed_total_interpretation() {
    let mut session = Session::new();
    let u = session.declare_sort("U").unwrap();
    let v = session.declare_sort("V").unwrap();
    let f = session.declare("f", &[u, v], v).unwrap();
    let p = session.declare("p", &[v], session.bool_sort()).unwrap();
    let a = session.declare("a", &[], u).unwrap();
    let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
    let (mut builder, false_value, true_value) = bool_builder(&snapshot);
    let u0 = builder.value(ExactValue::Uninterpreted {
        sort: u,
        ordinal: 0,
    });
    let v0 = builder.value(ExactValue::Uninterpreted {
        sort: v,
        ordinal: 0,
    });
    let v1 = builder.value(ExactValue::Uninterpreted {
        sort: v,
        ordinal: 1,
    });
    builder.domain(u, vec![u0]);
    builder.domain(v, vec![v0, v1]);
    builder.interpretation(f, Some(v1), vec![FunctionRow::new(vec![u0, v0], v0)]);
    builder.interpretation(
        p,
        Some(true_value),
        vec![FunctionRow::new(vec![v0], false_value)],
    );
    builder.interpretation(a, Some(u0), vec![]);
    assert!(matches!(
        check(&snapshot, builder.finish()),
        Ok(Certification::Certified(_))
    ));
}

fn fixed_sort_snapshot(boolean: bool) -> (QuerySnapshot, Sort) {
    use crate::query::{CaptureInputs, LiveSignature, SessionConfig};
    use crate::term::Context;

    let mut context = Context::new();
    let sort = if boolean {
        context.bool_sort()
    } else {
        context.string_reglan_sorts().unwrap().0
    };
    let snapshot = QuerySnapshot::capture(
        &context,
        CaptureInputs {
            scope: None,
            assertion_depths: Vec::new(),
            generation: 0,
            assertions: Vec::new(),
            assumption_sources: Vec::new(),
            assumptions: Vec::new(),
            config: SessionConfig::default(),
            limits: CheckLimits::default(),
            signature: LiveSignature {
                sorts: vec![sort],
                ..LiveSignature::default()
            },
        },
    )
    .unwrap();
    (snapshot, sort)
}

#[test]
fn unsupported_sort_stays_reasoned_incomplete() {
    let (snapshot, _) = fixed_sort_snapshot(false);
    let (mut builder, _, _) = bool_builder(&snapshot);
    builder.coverage(DomainCoverage::UnresolvedNonFinite);
    let candidate = builder.finish();
    assert!(matches!(
        check(&snapshot, candidate),
        Ok(Certification::Incomplete(
            CertifierIncomplete::UnresolvedNonFiniteDomains
        ))
    ));
}

#[test]
fn a_missing_finite_domain_is_not_hidden_by_unsupported_evaluation() {
    let (snapshot, sort) = fixed_sort_snapshot(false);
    structural_rule(&snapshot, || {
        (
            bool_builder(&snapshot).0,
            GroundCandidateError::MissingDomain(sort),
        )
    });
}

#[test]
fn a_fixed_theory_sort_cannot_be_a_finite_ordinal_universe() {
    let (snapshot, sort) = fixed_sort_snapshot(false);
    structural_rule(&snapshot, || {
        let (mut builder, _, _) = bool_builder(&snapshot);
        let value = builder.value(ExactValue::Uninterpreted { sort, ordinal: 0 });
        builder.domain(sort, vec![value]);
        (builder, GroundCandidateError::UnknownValueSort(sort))
    });
}

#[test]
fn the_boolean_sort_cannot_be_an_ordinal_universe_in_a_captured_signature() {
    let (snapshot, sort) = fixed_sort_snapshot(true);
    structural_rule(&snapshot, || {
        let (mut builder, _, _) = bool_builder(&snapshot);
        let value = builder.value(ExactValue::Uninterpreted { sort, ordinal: 0 });
        builder.domain(sort, vec![value]);
        (builder, GroundCandidateError::UnknownValueSort(sort))
    });
}

#[test]
fn unsupported_ground_evaluation_never_counts_as_satisfied() {
    let (snapshot, sort) = fixed_sort_snapshot(false);
    let (mut builder, _, _) = bool_builder(&snapshot);
    let value = builder.value(ExactValue::Uninterpreted { sort, ordinal: 0 });
    builder.domain(sort, vec![value]);
    let candidate = builder.finish();
    let control = CheckControl::new(snapshot.limits());
    let mut poller = Poller::new(&control);
    let checked = qf_uf::validate_candidate(&snapshot, candidate.candidate(), &mut poller).unwrap();
    let result =
        evaluate_ground_originals(&snapshot, candidate.candidate(), &checked, &mut poller).unwrap();
    let reason = CertifierIncomplete::Ground(qf_uf::CertifierIncomplete::UnsupportedSort(sort));
    assert_eq!(result, ObligationResult::Unresolved(reason));
    assert_eq!(result.require_satisfied(), Ok(Some(reason)));
}

#[test]
fn sorted_domain_validation_polls_after_structural_validation() {
    use std::cell::Cell;
    use std::rc::Rc;
    use std::time::Duration;

    let mut session = Session::new();
    let sort = session.declare_sort("U").unwrap();
    let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
    let build = || {
        let (mut builder, _, _) = bool_builder(&snapshot);
        let members = (0..4096)
            .map(|ordinal| builder.value(ExactValue::Uninterpreted { sort, ordinal }))
            .collect();
        builder.domain(sort, members);
        builder.finish()
    };
    let limits = CheckLimits {
        timeout: Some(Duration::from_nanos(1)),
        ..CheckLimits::default()
    };
    let calls = Rc::new(Cell::new(0));
    let control = CheckControl::with_test_clock(&limits, {
        let calls = Rc::clone(&calls);
        move || {
            calls.set(calls.get() + 1);
            Duration::ZERO
        }
    });
    let candidate = build();
    let mut poller = Poller::new(&control);
    poller.visit().unwrap();
    qf_uf::unsupported_reason(&snapshot, &mut poller).unwrap();
    qf_uf::validate_candidate(&snapshot, candidate.candidate(), &mut poller).unwrap();
    let structural_polls = calls.get();
    let stopped = CheckControl::with_test_clock(&limits, {
        let calls = Rc::new(Cell::new(0));
        move || {
            calls.set(calls.get() + 1);
            if calls.get() > structural_polls {
                Duration::from_nanos(1)
            } else {
                Duration::ZERO
            }
        }
    });
    assert_eq!(
        check_finite_ground(&snapshot, build(), &stopped).unwrap_err(),
        CertifierFailure::Stopped(StopReason::TimedOut)
    );
}
