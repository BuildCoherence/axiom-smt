use crate::certify::candidate::{CandidateBuilder, DomainCoverage, ExactValue, FunctionRow};
use crate::check_control::{ResourceKind, StopReason};
use crate::query::quantified::QuantifiedFixtureBuilder;
use crate::query::{CancellationToken, CheckLimits};
use crate::session::{CheckStatus, Session};
use crate::term::quantified::OriginalKind;
use crate::term::{Declaration, Operator, Sort, Term};

use super::*;
use crate::certify::schema::InputOccurrence;

#[path = "reference_reader.rs"]
mod reference_reader;

fn control() -> CheckControl {
    CheckControl::new(&CheckLimits::default())
}

#[test]
fn finite_receipt_does_not_relax_ground_capture_guards() {
    let mut fixture = Fixture::new();
    let snapshot = fixture.capture(&[], false);
    let candidate = fixture.candidate(
        &snapshot,
        [true, true],
        true,
        DomainCoverage::FiniteUniverse,
    );
    assert!(matches!(
        crate::certify::qf_uf::check_qf_uf(&snapshot, candidate.into_candidate(), &control()),
        Err(crate::certify::qf_uf::CertifierFailure::Rejected(
            crate::certify::qf_uf::CandidateError::WrongCapture
        ))
    ));
    let candidate = fixture.candidate(
        &snapshot,
        [true, true],
        true,
        DomainCoverage::FiniteUniverse,
    );
    assert!(matches!(
        crate::certify::quantified_eval::check_finite_ground(&snapshot, candidate, &control()),
        Err(crate::certify::quantified_eval::CertifierFailure::Rejected(
            crate::certify::quantified_eval::CandidateError::Ground(
                crate::certify::qf_uf::CandidateError::WrongCapture
            )
        ))
    ));
}

#[test]
fn empty_or_missing_binder_only_domain_cannot_mint_a_receipt() {
    let mut session = Session::try_with_config(crate::query::SessionConfig {
        logic: crate::query::Logic::Uf,
        ..crate::query::SessionConfig::default()
    })
    .unwrap();
    let sort = session.declare_sort("S").unwrap();
    let no = session.bool_const(false).unwrap();
    let quantified = session.forall(sort, no).unwrap();
    session.assert(quantified, None).unwrap();
    let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
    for empty in [false, true] {
        let mut builder = CandidateBuilder::new(&snapshot).unwrap();
        let _no = builder.value(ExactValue::Bool(false));
        let yes = builder.value(ExactValue::Bool(true));
        if empty {
            builder.domain(sort, vec![]);
        }
        for id in 0..snapshot.term_table().query_len() as u32 {
            builder.reconstructed_term(id, yes);
        }
        let result = certify_finite(
            &snapshot,
            CandidateEnvelope::finite(builder.finish()),
            &control(),
            EvaluationBudget::default(),
        );
        assert!(matches!(result, Err(EvaluationFailure::Rejected(_))));
    }
}

struct Fixture {
    session: Session,
    universe: Sort,
    predicate: Declaration,
    guard: Declaration,
    guard_term: Term,
    negative_guard: Term,
}

impl Fixture {
    fn new() -> Self {
        let mut session = Session::new();
        let universe = session.declare_sort("U").unwrap();
        let predicate = session
            .declare("p", &[universe], session.bool_sort())
            .unwrap();
        let guard = session.declare("guard", &[], session.bool_sort()).unwrap();
        let guard_term = session.apply(guard, &[]).unwrap();
        let negative_guard = session.construct(Operator::Not, &[guard_term]).unwrap();
        session.push(1).unwrap();
        let yes = session.bool_const(true).unwrap();
        session.assert(yes, None).unwrap();
        session.assert(yes, None).unwrap();
        Self {
            session,
            universe,
            predicate,
            guard,
            guard_term,
            negative_guard,
        }
    }

    fn capture(&mut self, assumptions: &[Term], guarded: bool) -> QuerySnapshot {
        let seed = self
            .session
            .prepare_query(assumptions, CheckLimits::default())
            .unwrap();
        let mut builder = QuantifiedFixtureBuilder::new(&seed).unwrap();
        let variable = builder.bound(&[self.universe], 0).unwrap();
        let body = builder
            .ground(
                Operator::Apply(self.predicate),
                seed.bool_sort(),
                &[variable],
            )
            .unwrap();
        let quantified = builder
            .quantifier(&[], OriginalKind::Forall, &[self.universe], body)
            .unwrap();
        let root = if guarded {
            let guard = builder
                .ground(Operator::Apply(self.guard), seed.bool_sort(), &[])
                .unwrap();
            builder
                .ground(Operator::Equal, seed.bool_sort(), &[guard, quantified])
                .unwrap()
        } else {
            quantified
        };
        builder.assertion(seed.assertions()[0].id, root).unwrap();
        builder.finish(&control()).unwrap()
    }

    fn candidate(
        &self,
        snapshot: &QuerySnapshot,
        predicate: [bool; 2],
        guard: bool,
        coverage: DomainCoverage,
    ) -> CandidateEnvelope {
        let mut builder = CandidateBuilder::new(snapshot).unwrap();
        let booleans = [
            builder.value(ExactValue::Bool(false)),
            builder.value(ExactValue::Bool(true)),
        ];
        let elements = [
            builder.value(ExactValue::Uninterpreted {
                sort: self.universe,
                ordinal: 0,
            }),
            builder.value(ExactValue::Uninterpreted {
                sort: self.universe,
                ordinal: 1,
            }),
        ];
        builder.domain(self.universe, elements.to_vec());
        builder.interpretation(
            self.predicate,
            Some(booleans[0]),
            (0..2)
                .map(|i| FunctionRow::new(vec![elements[i]], booleans[usize::from(predicate[i])]))
                .collect(),
        );
        builder.interpretation(self.guard, Some(booleans[usize::from(guard)]), vec![]);
        let mut ground: Vec<bool> = Vec::new();
        for id in 0..snapshot.term_table().query_len() as u32 {
            let truth = match snapshot.term_table().node(id).operator {
                Operator::BoolConst(value) => value,
                Operator::Apply(declaration) if declaration == self.guard => guard,
                Operator::Not => !ground[snapshot.term_table().args(id)[0] as usize],
                _ => panic!("unexpected ground term"),
            };
            ground.push(truth);
            builder.reconstructed_term(id, booleans[usize::from(truth)]);
        }
        CandidateEnvelope::new(builder.finish(), coverage)
    }

    fn certify(&self, snapshot: &QuerySnapshot, predicate: [bool; 2]) -> FiniteCertification {
        certify_finite(
            snapshot,
            self.candidate(snapshot, predicate, true, DomainCoverage::FiniteUniverse),
            &control(),
            EvaluationBudget::default(),
        )
        .unwrap()
    }
}

#[derive(Default)]
struct AnswerSink {
    values: Vec<CheckStatus>,
}

impl AnswerSink {
    fn prepare(
        snapshot: &QuerySnapshot,
        candidate: &CompletedCandidate,
        handle: &CertifiedFiniteCandidate,
    ) -> Result<CheckStatus, PublicationRefusal> {
        handle.authorize(snapshot, candidate)?;
        Ok(CheckStatus::Sat)
    }
}

#[derive(Default)]
struct ModelSink {
    values: Vec<Vec<ExactValue>>,
}

impl ModelSink {
    fn prepare(
        snapshot: &QuerySnapshot,
        candidate: &CompletedCandidate,
        handle: &CertifiedFiniteCandidate,
    ) -> Result<Vec<ExactValue>, PublicationRefusal> {
        handle.authorize(snapshot, candidate)?;
        Ok(candidate.values().to_vec())
    }
}

struct MockFinalizer<'a> {
    snapshot: &'a QuerySnapshot,
    answer: AnswerSink,
    model: ModelSink,
}

#[derive(Debug)]
enum MockFailure {
    Evaluation(EvaluationFailure),
    Publication(PublicationRefusal),
    InternalError(Box<RejectedOriginal>),
}

#[derive(Debug)]
struct RejectedOriginal {
    envelope: CandidateEnvelope,
    obligation: super::super::finite::RootEvaluation,
    evaluation: super::super::finite::FiniteEvaluation,
}

impl<'a> MockFinalizer<'a> {
    fn new(snapshot: &'a QuerySnapshot) -> Self {
        Self {
            snapshot,
            answer: AnswerSink::default(),
            model: ModelSink::default(),
        }
    }

    fn publish(
        &mut self,
        candidate: &CompletedCandidate,
        handle: &CertifiedFiniteCandidate,
    ) -> Result<(), PublicationRefusal> {
        let answer = AnswerSink::prepare(self.snapshot, candidate, handle)?;
        let model = ModelSink::prepare(self.snapshot, candidate, handle)?;
        self.answer.values.push(answer);
        self.model.values.push(model);
        Ok(())
    }

    fn complete(
        &mut self,
        envelope: CandidateEnvelope,
        control: &CheckControl,
        budget: EvaluationBudget,
    ) -> Result<FiniteCertification, MockFailure> {
        let result = certify_finite(self.snapshot, envelope, control, budget)
            .map_err(MockFailure::Evaluation)?;
        match result {
            FiniteCertification::Certified(handle) => {
                self.publish(handle.candidate(), &handle)
                    .map_err(MockFailure::Publication)?;
                Ok(FiniteCertification::Certified(handle))
            }
            FiniteCertification::False {
                envelope,
                obligation,
                evaluation,
            } => Err(MockFailure::InternalError(Box::new(RejectedOriginal {
                envelope,
                obligation,
                evaluation,
            }))),
            FiniteCertification::Incomplete(reason) => Ok(FiniteCertification::Incomplete(reason)),
        }
    }

    fn empty(&self) -> bool {
        self.answer.values.is_empty() && self.model.values.is_empty()
    }
}

fn certified(result: FiniteCertification) -> CertifiedFiniteCandidate {
    match result {
        FiniteCertification::Certified(handle) => handle,
        other => panic!("expected a certified finite candidate: {other:?}"),
    }
}

#[test]
fn quant_eval_false_originals_veto_mock_publication() {
    let mut fixture = Fixture::new();
    let snapshot = fixture.capture(&[], false);
    let mut finalizer = MockFinalizer::new(&snapshot);
    let Err(MockFailure::InternalError(rejected)) = finalizer.complete(
        fixture.candidate(
            &snapshot,
            [true, false],
            true,
            DomainCoverage::FiniteUniverse,
        ),
        &control(),
        EvaluationBudget::default(),
    ) else {
        panic!("a false original cannot have a handle")
    };
    let RejectedOriginal {
        obligation,
        evaluation,
        ..
    } = *rejected;
    assert_eq!(
        obligation.occurrence,
        InputOccurrence::Assertion(snapshot.assertions()[0].id)
    );
    assert!(!obligation.value);
    assert!(obligation.witness.is_some());
    assert_eq!(evaluation.roots.len(), 1);
    assert!(finalizer.empty());
    eprintln!(
        "rejected original assertion {:?}",
        snapshot.assertions()[0].id
    );

    let assumptions = [
        fixture.guard_term,
        fixture.guard_term,
        fixture.negative_guard,
    ];
    let snapshot = fixture.capture(&assumptions, true);
    let mut finalizer = MockFinalizer::new(&snapshot);
    let Err(MockFailure::InternalError(rejected)) = finalizer.complete(
        fixture.candidate(
            &snapshot,
            [true, true],
            true,
            DomainCoverage::FiniteUniverse,
        ),
        &control(),
        EvaluationBudget::default(),
    ) else {
        panic!("a false assumption cannot have a handle")
    };
    let RejectedOriginal {
        obligation,
        evaluation,
        ..
    } = *rejected;
    assert_eq!(obligation.occurrence, InputOccurrence::Assumption(2));
    assert!(evaluation.roots[..4].iter().all(|root| root.value));
    let original = snapshot.original_view().unwrap();
    let assumptions = original.assumptions().collect::<Vec<_>>();
    assert_eq!(assumptions[0].atom, assumptions[1].atom);
    assert_eq!(assumptions[0].ordinal, 0);
    assert_eq!(assumptions[1].ordinal, 1);
    assert!(!assumptions[0].negated);
    assert!(!assumptions[1].negated);
    assert!(assumptions[2].negated);
    assert_ne!(assumptions[2].root, assumptions[2].atom);
    assert!(finalizer.empty());
    eprintln!("rejected original assumption ordinal 2");
}

#[test]
fn duplicated_positive_assumption_keeps_its_first_false_ordinal() {
    let mut fixture = Fixture::new();
    let assumptions = [
        fixture.negative_guard,
        fixture.guard_term,
        fixture.guard_term,
    ];
    let snapshot = fixture.capture(&assumptions, true);
    let candidate = fixture.candidate(
        &snapshot,
        [false, false],
        false,
        DomainCoverage::FiniteUniverse,
    );
    let FiniteCertification::False {
        obligation,
        evaluation,
        ..
    } = certify_finite(
        &snapshot,
        candidate,
        &control(),
        EvaluationBudget::default(),
    )
    .unwrap()
    else {
        panic!("the second assumption is false")
    };
    assert_eq!(obligation.occurrence, InputOccurrence::Assumption(1));
    assert!(evaluation.roots[..3].iter().all(|root| root.value));
    let assumptions = snapshot
        .original_view()
        .unwrap()
        .assumptions()
        .collect::<Vec<_>>();
    assert!(assumptions[0].negated);
    assert_eq!(assumptions[1].atom, assumptions[2].atom);
    assert_eq!(assumptions[1].ordinal, 1);
    assert_eq!(assumptions[2].ordinal, 2);
    assert!(MockFinalizer::new(&snapshot).empty());
}

#[test]
fn quant_eval_mock_recovery_rebinds_scope_and_candidate() {
    let mut fixture = Fixture::new();
    let snapshot = fixture.capture(&[], false);
    let mut finalizer = MockFinalizer::new(&snapshot);
    let Err(MockFailure::InternalError(rejected)) = finalizer.complete(
        fixture.candidate(
            &snapshot,
            [true, false],
            true,
            DomainCoverage::FiniteUniverse,
        ),
        &control(),
        EvaluationBudget::default(),
    ) else {
        panic!("first candidate is false")
    };
    let RejectedOriginal { evaluation, .. } = *rejected;
    assert_eq!(evaluation.witnesses.len(), 1);
    let incomplete = fixture.candidate(&snapshot, [true, true], true, DomainCoverage::Observed);
    assert!(matches!(
        finalizer.complete(incomplete, &control(), EvaluationBudget::default()),
        Ok(FiniteCertification::Incomplete(
            CertifierIncomplete::ObservedDomains
        ))
    ));
    let token = CancellationToken::new();
    token.cancel();
    let stopped = CheckControl::new(&CheckLimits {
        cancellation: Some(token),
        ..CheckLimits::default()
    });
    let candidate = fixture.candidate(
        &snapshot,
        [true, true],
        true,
        DomainCoverage::FiniteUniverse,
    );
    assert!(matches!(
        finalizer.complete(candidate, &stopped, EvaluationBudget::default()),
        Err(MockFailure::Evaluation(EvaluationFailure::Stopped(
            StopReason::Cancelled
        )))
    ));
    assert!(finalizer.empty());
    let handle = certified(
        finalizer
            .complete(
                fixture.candidate(
                    &snapshot,
                    [true, true],
                    true,
                    DomainCoverage::FiniteUniverse,
                ),
                &control(),
                EvaluationBudget::default(),
            )
            .unwrap(),
    );
    assert_eq!(handle.envelope().coverage(), DomainCoverage::FiniteUniverse);
    assert_eq!(handle.evaluation().visited_assignments, 2);
    assert!(handle.evaluation().visited_nodes > 0);
    assert_eq!(handle.evaluation().roots.len(), 2);
    assert!(handle.evaluation().witnesses.is_empty());
    assert_eq!(finalizer.answer.values, [CheckStatus::Sat]);
    assert_eq!(
        finalizer.model.values,
        [handle.candidate().values().to_vec()]
    );
    let replacement = certified(fixture.certify(&snapshot, [true, true]));
    assert_eq!(
        finalizer.publish(replacement.candidate(), &handle),
        Err(PublicationRefusal::WrongCandidate)
    );
    assert_eq!(finalizer.answer.values.len(), 1);
    assert_eq!(finalizer.model.values.len(), 1);
}

#[test]
fn old_handle_after_pop_has_a_typed_refusal() {
    let mut fixture = Fixture::new();
    let snapshot = fixture.capture(&[], false);
    let handle = certified(fixture.certify(&snapshot, [true, true]));
    fixture.session.pop(1).unwrap();
    let mut finalizer = MockFinalizer::new(&snapshot);
    assert_eq!(
        finalizer.publish(handle.candidate(), &handle),
        Err(PublicationRefusal::Originals(
            OriginalLookupError::StaleScope
        ))
    );
    assert!(finalizer.empty());
}

#[test]
fn old_handle_after_reset_has_a_typed_refusal() {
    let mut fixture = Fixture::new();
    let snapshot = fixture.capture(&[], false);
    let handle = certified(fixture.certify(&snapshot, [true, true]));
    fixture.session.reset().unwrap();
    let mut finalizer = MockFinalizer::new(&snapshot);
    assert_eq!(
        finalizer.publish(handle.candidate(), &handle),
        Err(PublicationRefusal::Originals(
            OriginalLookupError::StaleScope
        ))
    );
    assert!(finalizer.empty());
}

#[test]
fn old_handle_after_new_check_has_a_typed_refusal() {
    let mut fixture = Fixture::new();
    let snapshot = fixture.capture(&[], false);
    let handle = certified(fixture.certify(&snapshot, [true, true]));
    let next = fixture.capture(&[], false);
    let mut finalizer = MockFinalizer::new(&next);
    assert_eq!(
        finalizer.publish(handle.candidate(), &handle),
        Err(PublicationRefusal::Originals(
            OriginalLookupError::WrongCapture
        ))
    );
    assert!(finalizer.empty());
}

#[test]
fn old_handle_after_changed_assumptions_has_a_typed_refusal() {
    let mut fixture = Fixture::new();
    let assumptions = [fixture.guard_term, fixture.guard_term];
    let snapshot = fixture.capture(&assumptions, false);
    let handle = certified(fixture.certify(&snapshot, [true, true]));
    let next = fixture.capture(&[fixture.negative_guard], false);
    let mut finalizer = MockFinalizer::new(&next);
    assert_eq!(
        finalizer.publish(handle.candidate(), &handle),
        Err(PublicationRefusal::Originals(
            OriginalLookupError::WrongCapture
        ))
    );
    assert!(finalizer.empty());
}

#[test]
fn other_capture_candidate_has_a_typed_refusal() {
    let mut fixture = Fixture::new();
    let snapshot = fixture.capture(&[], false);
    let foreign = fixture.capture(&[], false);
    let candidate = fixture.candidate(&foreign, [true, true], true, DomainCoverage::FiniteUniverse);
    assert!(matches!(
        certify_finite(
            &snapshot,
            candidate,
            &control(),
            EvaluationBudget::default()
        ),
        Err(EvaluationFailure::Lookup(OriginalLookupError::WrongCapture))
    ));
    assert!(MockFinalizer::new(&snapshot).empty());
}

#[test]
fn earlier_candidate_evidence_has_a_typed_refusal_in_both_sinks() {
    let mut fixture = Fixture::new();
    let snapshot = fixture.capture(&[], false);
    let first = certified(fixture.certify(&snapshot, [true, true]));
    let later = certified(fixture.certify(&snapshot, [true, true]));
    assert_eq!(
        AnswerSink::prepare(&snapshot, later.candidate(), &first),
        Err(PublicationRefusal::WrongCandidate)
    );
    assert_eq!(
        ModelSink::prepare(&snapshot, later.candidate(), &first),
        Err(PublicationRefusal::WrongCandidate)
    );
    let mut finalizer = MockFinalizer::new(&snapshot);
    assert_eq!(
        finalizer.publish(later.candidate(), &first),
        Err(PublicationRefusal::WrongCandidate)
    );
    assert!(finalizer.empty());
    finalizer.publish(later.candidate(), &later).unwrap();
    assert_eq!(finalizer.answer.values.len(), 1);
    assert_eq!(finalizer.model.values.len(), 1);
}

#[test]
fn incomplete_and_evaluation_failures_have_no_certified_handle() {
    let mut fixture = Fixture::new();
    let snapshot = fixture.capture(&[], false);
    let candidate = fixture.candidate(
        &snapshot,
        [true, true],
        true,
        DomainCoverage::UnresolvedNonFinite,
    );
    assert!(matches!(
        certify_finite(
            &snapshot,
            candidate,
            &control(),
            EvaluationBudget::default()
        ),
        Ok(FiniteCertification::Incomplete(
            CertifierIncomplete::UnresolvedNonFiniteDomains
        ))
    ));
    let candidate = fixture.candidate(
        &snapshot,
        [true, true],
        true,
        DomainCoverage::FiniteUniverse,
    );
    assert!(matches!(
        certify_finite(
            &snapshot,
            candidate,
            &control(),
            EvaluationBudget {
                assignments: 0,
                nodes: usize::MAX
            }
        ),
        Err(EvaluationFailure::Stopped(StopReason::ResourceExhausted(
            ResourceKind::Steps
        )))
    ));
    let mut candidate = fixture.candidate(
        &snapshot,
        [true, true],
        true,
        DomainCoverage::FiniteUniverse,
    );
    let foreign = fixture.candidate(
        &snapshot,
        [true, true],
        true,
        DomainCoverage::FiniteUniverse,
    );
    candidate.replace_default_for_test(
        0,
        crate::certify::candidate::ValueRef::at(foreign.candidate(), 0),
    );
    assert!(matches!(
        certify_finite(
            &snapshot,
            candidate,
            &control(),
            EvaluationBudget::default()
        ),
        Err(EvaluationFailure::Rejected(_))
    ));
    assert!(MockFinalizer::new(&snapshot).empty());
}

#[test]
fn product_overflow_has_no_positive_handle() {
    let mut fixture = Fixture::new();
    let seed = fixture
        .session
        .prepare_query(&[], CheckLimits::default())
        .unwrap();
    let axes = vec![fixture.universe; usize::BITS as usize + 1];
    let mut builder = QuantifiedFixtureBuilder::new(&seed).unwrap();
    let variable = builder.bound(&axes, 0).unwrap();
    let body = builder
        .ground(Operator::Equal, seed.bool_sort(), &[variable, variable])
        .unwrap();
    let root = builder
        .quantifier(&[], OriginalKind::Forall, &axes, body)
        .unwrap();
    builder.assertion(seed.assertions()[0].id, root).unwrap();
    let snapshot = builder.finish(&control()).unwrap();
    let candidate = fixture.candidate(
        &snapshot,
        [true, true],
        true,
        DomainCoverage::FiniteUniverse,
    );
    assert!(matches!(
        certify_finite(
            &snapshot,
            candidate,
            &control(),
            EvaluationBudget::default()
        ),
        Err(EvaluationFailure::Refused(
            super::super::finite::EvaluationRefusal::ProductOverflow
        ))
    ));
    assert!(MockFinalizer::new(&snapshot).empty());
}

#[test]
fn timeout_has_no_positive_handle() {
    let mut fixture = Fixture::new();
    let snapshot = fixture.capture(&[], false);
    let timed_out = CheckControl::new(&CheckLimits {
        timeout: Some(std::time::Duration::ZERO),
        ..CheckLimits::default()
    });
    let candidate = fixture.candidate(
        &snapshot,
        [true, true],
        true,
        DomainCoverage::FiniteUniverse,
    );
    assert!(matches!(
        certify_finite(
            &snapshot,
            candidate,
            &timed_out,
            EvaluationBudget::default()
        ),
        Err(EvaluationFailure::Stopped(StopReason::TimedOut))
    ));
    assert!(MockFinalizer::new(&snapshot).empty());
}

#[test]
fn quant_eval_bounded_models_match_two_references() {
    let source =
        std::fs::read_to_string(reference_reader::directory().join("manifest.tsv")).unwrap();
    let entries = reference_reader::manifest(&source).unwrap();
    assert_eq!(entries.len(), 6);
    assert_eq!(entries.iter().filter(|entry| entry.sat).count(), 3);
    for entry in entries {
        let reference = reference_reader::read(&entry).unwrap();
        assert_eq!(
            reference.independent_truth(&reference.rows),
            entry.sat,
            "{}",
            entry.file
        );
        let candidate = reference.candidate(&reference.rows);
        let mut finalizer = MockFinalizer::new(&reference.snapshot);
        let result = finalizer.complete(candidate, &control(), EvaluationBudget::default());
        match result {
            Ok(FiniteCertification::Certified(handle)) => {
                assert!(entry.sat, "{} cannot publish", entry.file);
                assert_eq!(handle.evaluation().roots.len(), 1);
                assert!(handle.evaluation().roots.iter().all(|root| root.value));
                assert_eq!(handle.envelope().coverage(), DomainCoverage::FiniteUniverse);
                assert_eq!(finalizer.answer.values, [CheckStatus::Sat]);
                assert_eq!(finalizer.model.values.len(), 1);
            }
            Err(MockFailure::InternalError(rejected)) => {
                let RejectedOriginal {
                    envelope,
                    obligation,
                    evaluation,
                } = *rejected;
                assert!(!entry.sat, "{} should be satisfied", entry.file);
                assert_eq!(
                    obligation.occurrence,
                    InputOccurrence::Assertion(reference.snapshot.assertions()[0].id)
                );
                let elements =
                    reference.counterexample(&envelope, &evaluation, obligation.witness.unwrap());
                assert!(!elements.is_empty());
                assert!(elements
                    .iter()
                    .all(|element| reference.elements.contains(element)));
                assert!(finalizer.empty());
                eprintln!("{}: checked counterexample {:?}", entry.file, elements);
            }
            other => panic!("unexpected finite reference result: {other:?}"),
        }
        let flipped = reference.flipped();
        assert_eq!(
            reference.independent_truth(&flipped),
            !entry.sat,
            "flipped {}",
            entry.file
        );
        let candidate = reference.candidate(&flipped);
        let result = certify_finite(
            &reference.snapshot,
            candidate,
            &control(),
            EvaluationBudget::default(),
        )
        .unwrap();
        assert_eq!(
            matches!(result, FiniteCertification::Certified(_)),
            !entry.sat,
            "flipped {}",
            entry.file
        );
        if entry.sat {
            assert!(matches!(result, FiniteCertification::False { .. }));
        }
    }
}

#[test]
fn reader_refuses_unknown_construct() {
    let path = reference_reader::directory().join("eval-finite-sat.smt2");
    let source = std::fs::read_to_string(path).unwrap();
    for (before, after) in [
        ("(p (f x))", "(forall ((p U)) (p p))"),
        ("(check-sat)", "(check-sat)\n(get-model)"),
        ("(exit)", "(get-model)"),
        ("(p (f x))", "(let ((z x)) (p z))"),
        ("(p (f x))", "(unknown x)"),
        ("(p x)", "(p unbound)"),
        ("(p x)", "(and (p x) (p x))"),
    ] {
        let bad = source.replace(before, after);
        assert_ne!(bad, source);
        assert!(reference_reader::Reference::parse(&bad).is_err(), "{after}");
    }
}

#[test]
fn closure_binder_cannot_shadow_a_pinned_domain_constant() {
    let source =
        std::fs::read_to_string(reference_reader::directory().join("eval-finite-sat.smt2"))
            .unwrap();
    let bad = source.replace(
        "(forall ((x U)) (or (= x a) (= x b)))",
        "(forall ((a U)) (or (= a a) (= a b)))",
    );
    assert_ne!(bad, source);
    assert_eq!(
        reference_reader::Reference::parse(&bad).err().as_deref(),
        Some("closure binder shadows a domain constant")
    );
}

#[test]
fn reader_refuses_variadic_equality_outside_its_binary_grammar() {
    let source =
        std::fs::read_to_string(reference_reader::directory().join("eval-finite-sat.smt2"))
            .unwrap();
    let bad = source.replace("(not (= (p x) (p (f x))))", "(= x x a)");
    assert_ne!(bad, source);
    assert_eq!(
        reference_reader::Reference::parse(&bad).err().as_deref(),
        Some("unsupported equality arity")
    );
}

#[test]
fn reader_rejects_incomplete_or_malformed_interpretations() {
    let path = reference_reader::directory().join("eval-finite-sat.smt2");
    let source = std::fs::read_to_string(path).unwrap();
    for (before, after, expected) in [
        (
            "(declare-sort U 0)",
            "(declare-sort (U) 0)",
            "expected an atom",
        ),
        (
            "(declare-fun f (U) U)",
            "(declare-fun f U U)",
            "expected a list",
        ),
        (
            "(declare-fun a () U)",
            "(declare-fun a () Bool)",
            "domain elements must be nullary universe constants",
        ),
        (
            "(assert (p a))",
            "(assert (\"p\" a))",
            "unsupported string token",
        ),
        ("(declare-sort U 0)", "", "missing sort"),
        ("(set-logic UF)", "(set-logic QF_UF)", "invalid logic"),
        (
            "(set-logic UF)",
            "(set-logic UF)\n(set-logic UF)",
            "invalid logic",
        ),
        ("(set-logic UF)", "", "missing reference commands"),
        (
            "(declare-sort U 0)",
            "(declare-sort U 1)",
            "invalid sort declaration",
        ),
        (
            "(declare-fun a () U)",
            "(declare-fun a () U)\n(declare-fun a () U)",
            "duplicate declaration",
        ),
        (
            "(declare-fun f (U) U)",
            "(declare-fun f (Bool) U)",
            "unsupported argument sort or arity",
        ),
        (
            "(declare-fun f (U) U)",
            "(declare-fun f (U U U) U)",
            "unsupported argument sort or arity",
        ),
        (
            "(declare-fun f (U) U)",
            "(declare-fun f (U) Real)",
            "unsupported result sort",
        ),
        (
            "(assert (p a))",
            "(assert (p a))\n(declare-fun c () U)",
            "invalid function declaration",
        ),
        (
            "(assert (p a))",
            "(assert (p a) (p b))",
            "invalid assertion command",
        ),
        (
            "(set-info :status sat)",
            "(set-info :other sat)",
            "unknown metadata",
        ),
        (
            "(set-info :status sat)",
            "(set-info :status unknown)",
            "undecided file status",
        ),
        ("(set-info :status sat)", "", "missing file status"),
        (
            "(check-sat)",
            "(check-sat)\n(check-sat)",
            "invalid check command",
        ),
        ("(exit)", "(exit extra)", "invalid exit command"),
        ("(exit)", "(exit)\n(check-sat)", "input after exit"),
        ("(exit)", "", "missing reference commands"),
        (
            "(distinct a b)",
            "(distinct a a)",
            "duplicate domain element",
        ),
        (
            "(distinct a b)",
            "(= a b)",
            "expected two distinct elements",
        ),
        (
            "(forall ((x U)) (or (= x a) (= x b)))",
            "(exists ((x U)) (or (= x a) (= x b)))",
            "missing finite closure",
        ),
        (
            "(forall ((x U)) (or (= x a) (= x b)))",
            "(forall () (or (= x a) (= x b)))",
            "invalid closure binder",
        ),
        (
            "(forall ((x U)) (or (= x a) (= x b)))",
            "(forall ((x Bool)) (or (= x a) (= x b)))",
            "invalid closure sort",
        ),
        (
            "(or (= x a) (= x b))",
            "(and (= x a) (= x b))",
            "invalid closure body",
        ),
        ("(= x a)", "(= a x)", "invalid closure equality"),
        (
            "(= x b)",
            "(= x a)",
            "closure does not match distinct elements",
        ),
        ("(declare-fun b () U)", "", "undeclared domain element"),
        (
            "(declare-fun b () U)",
            "(declare-fun b () U)\n(declare-fun c () U)",
            "unfixed domain constant",
        ),
        ("(= (f a) b)", "(= (f a) c)", "pin outside finite universe"),
        ("(not (p b))", "(not (p b) (p a))", "invalid negative pin"),
        (
            "(assert (p a))",
            "(assert (z a))",
            "unknown pinned declaration",
        ),
        (
            "(assert (p a))",
            "(assert (p c))",
            "invalid pinned arguments",
        ),
        (
            "(assert (p a))",
            "(assert (p a b))",
            "invalid pinned arguments",
        ),
        (
            "(assert (p a))",
            "(assert (= (p a) a))",
            "pin result sort mismatch",
        ),
        (
            "(assert (p a))",
            "(assert (p a))\n(assert (p a))",
            "duplicate table pin",
        ),
        ("(assert (p a))", "", "incomplete function table"),
    ] {
        let bad = source.replace(before, after);
        assert_ne!(bad, source);
        assert_eq!(
            reference_reader::Reference::parse(&bad).err().as_deref(),
            Some(expected),
            "{after}"
        );
    }
}

#[test]
fn manifest_requires_six_unique_decided_agreeing_references() {
    let source =
        std::fs::read_to_string(reference_reader::directory().join("manifest.tsv")).unwrap();
    let first = source.lines().nth(1).unwrap();
    let hash = first.split('\t').nth(1).unwrap();
    let file = first.split('\t').next().unwrap();
    let variants = [
        (
            source.replace("expected_status", "unknown_column"),
            "invalid manifest header",
        ),
        (
            source.replacen(first, &first.replace("\tsat\tsat\tsat", "\tsat\tsat"), 1),
            "invalid manifest columns",
        ),
        (
            source.replace(file, &format!("../{file}")),
            "invalid fixture name",
        ),
        (format!("{source}{first}\n"), "duplicate fixture"),
        (source.replace(hash, "xyz"), "invalid sha256"),
        (
            source.replacen("\tsat\tsat\tsat", "\tunknown\tunknown\tunknown", 1),
            "undecided reference status",
        ),
        (
            source.replacen("\tsat\tsat\tsat", "\tsat\tunknown\tsat", 1),
            "reference disagreement",
        ),
        (
            source.lines().take(6).collect::<Vec<_>>().join("\n"),
            "expected six reference fixtures",
        ),
    ];
    for (bad, expected) in variants {
        assert_ne!(bad, source);
        assert_eq!(
            reference_reader::manifest(&bad).err().as_deref(),
            Some(expected)
        );
    }
}

#[test]
fn file_digest_and_declared_status_must_match_manifest() {
    let source =
        std::fs::read_to_string(reference_reader::directory().join("manifest.tsv")).unwrap();
    let entry = reference_reader::manifest(&source).unwrap().remove(0);
    let mut wrong_hash = reference_reader::ManifestEntry {
        file: entry.file.clone(),
        sha256: entry.sha256.clone(),
        sat: entry.sat,
    };
    let replacement = if wrong_hash.sha256.starts_with('0') {
        "1"
    } else {
        "0"
    };
    wrong_hash.sha256.replace_range(..1, replacement);
    assert_eq!(
        reference_reader::read(&wrong_hash).err().as_deref(),
        Some("fixture sha256 mismatch")
    );
    let wrong_status = reference_reader::ManifestEntry {
        file: entry.file,
        sha256: entry.sha256,
        sat: !entry.sat,
    };
    assert_eq!(
        reference_reader::read(&wrong_status).err().as_deref(),
        Some("file status differs from manifest")
    );
}

#[test]
fn scope_retired_after_positive_evaluation_vetoes_both_sinks() {
    use std::cell::Cell;
    use std::rc::Rc;
    use std::time::Duration;

    let mut fixture = Fixture::new();
    let snapshot = fixture.capture(&[], false);
    let limits = CheckLimits {
        timeout: Some(Duration::from_secs(1)),
        ..CheckLimits::default()
    };
    let calls = Rc::new(Cell::new(0usize));
    let counted = CheckControl::with_test_clock(&limits, {
        let calls = Rc::clone(&calls);
        move || {
            calls.set(calls.get() + 1);
            Duration::ZERO
        }
    });
    let candidate = fixture.candidate(
        &snapshot,
        [true, true],
        true,
        DomainCoverage::FiniteUniverse,
    );
    assert!(matches!(
        certify_finite(&snapshot, candidate, &counted, EvaluationBudget::default()),
        Ok(FiniteCertification::Certified(_))
    ));
    let last_poll = calls.get();
    assert!(last_poll > 1);
    let calls = Rc::new(Cell::new(0usize));
    let retiring = CheckControl::with_test_clock(&limits, {
        let calls = Rc::clone(&calls);
        let scope = std::sync::Arc::clone(snapshot.scope());
        move || {
            calls.set(calls.get() + 1);
            if calls.get() == last_poll {
                scope.retire();
            }
            Duration::ZERO
        }
    });
    let candidate = fixture.candidate(
        &snapshot,
        [true, true],
        true,
        DomainCoverage::FiniteUniverse,
    );
    let mut finalizer = MockFinalizer::new(&snapshot);
    assert!(matches!(
        finalizer.complete(candidate, &retiring, EvaluationBudget::default()),
        Err(MockFailure::Publication(PublicationRefusal::Originals(
            OriginalLookupError::StaleScope
        )))
    ));
    assert!(finalizer.empty());
}

#[test]
fn reader_resolves_nested_binders_before_outer_names() {
    let source =
        std::fs::read_to_string(reference_reader::directory().join("eval-shadowing-sat.smt2"))
            .unwrap();
    let source = source.replace(
        "(forall ((x U)) (forall ((y U)) (=> (= x y) (forall ((x U)) (p x)))))",
        "(forall ((x U)) (=> (= x a) (exists ((x U)) (not (= x a)))))",
    );
    let reference = reference_reader::Reference::parse(&source).unwrap();
    assert!(reference.independent_truth(&reference.rows));
    let mut finalizer = MockFinalizer::new(&reference.snapshot);
    let result = finalizer
        .complete(
            reference.candidate(&reference.rows),
            &control(),
            EvaluationBudget::default(),
        )
        .unwrap();
    assert!(matches!(result, FiniteCertification::Certified(_)));
    assert_eq!(finalizer.answer.values, [CheckStatus::Sat]);
    assert_eq!(finalizer.model.values.len(), 1);
}

#[test]
fn reader_keeps_operator_arguments_in_source_order() {
    let source =
        std::fs::read_to_string(reference_reader::directory().join("eval-finite-sat.smt2"))
            .unwrap();
    let source = source.replace(
        "(not (= (p x) (p (f x))))",
        "(=> (p x) (exists ((y U)) (p y)))",
    );
    let reference = reference_reader::Reference::parse(&source).unwrap();
    assert!(reference.independent_truth(&reference.rows));
    let mut finalizer = MockFinalizer::new(&reference.snapshot);
    let result = finalizer
        .complete(
            reference.candidate(&reference.rows),
            &control(),
            EvaluationBudget::default(),
        )
        .unwrap();
    assert!(matches!(result, FiniteCertification::Certified(_)));
    assert_eq!(finalizer.answer.values, [CheckStatus::Sat]);
    assert_eq!(finalizer.model.values.len(), 1);
}

#[test]
fn unfinished_reference_input_is_refused() {
    use crate::reader::SExprReader;
    let mut reader = SExprReader::new("unfinished-reference");
    reader.feed(b"(assert true)").unwrap();
    assert_eq!(
        reference_reader::collect_forms(&mut reader)
            .err()
            .as_deref(),
        Some("unfinished reference input")
    );
    let mut reader = SExprReader::new("truncated-reference");
    reader.feed(b"(assert (").unwrap();
    reader.finish();
    assert!(reference_reader::collect_forms(&mut reader).is_err());
}

#[test]
fn reader_keeps_outer_variables_inside_nested_binders() {
    let source =
        std::fs::read_to_string(reference_reader::directory().join("eval-finite-sat.smt2"))
            .unwrap();
    let source = source.replace(
        "(not (= (p x) (p (f x))))",
        "(=> (= x a) (forall ((y U)) (p x)))",
    );
    let reference = reference_reader::Reference::parse(&source).unwrap();
    assert!(reference.independent_truth(&reference.rows));
    let mut finalizer = MockFinalizer::new(&reference.snapshot);
    let candidate = reference.candidate(&reference.rows);
    assert!(matches!(
        finalizer.complete(candidate, &control(), EvaluationBudget::default()),
        Ok(FiniteCertification::Certified(_))
    ));
    assert_eq!(finalizer.answer.values, [CheckStatus::Sat]);
    assert_eq!(finalizer.model.values.len(), 1);
}

#[test]
fn reader_uses_pinned_constants_and_disjunction() {
    let source =
        std::fs::read_to_string(reference_reader::directory().join("eval-finite-sat.smt2"))
            .unwrap();
    let source = source.replace("(not (= (p x) (p (f x))))", "(or (= x a) (= x b))");
    let reference = reference_reader::Reference::parse(&source).unwrap();
    assert!(reference.independent_truth(&reference.rows));
    let mut finalizer = MockFinalizer::new(&reference.snapshot);
    let candidate = reference.candidate(&reference.rows);
    assert!(matches!(
        finalizer.complete(candidate, &control(), EvaluationBudget::default()),
        Ok(FiniteCertification::Certified(_))
    ));
    assert_eq!(finalizer.answer.values, [CheckStatus::Sat]);
    assert_eq!(finalizer.model.values.len(), 1);
}

#[test]
fn reader_checks_counterexample_below_a_boolean_root() {
    let source =
        std::fs::read_to_string(reference_reader::directory().join("eval-finite-unsat.smt2"))
            .unwrap();
    let source = source.replace(
        "(assert (forall ((x U)) (=> (p x) (p (f x)))))",
        "(assert (= (forall ((x U)) (=> (p x) (p (f x)))) (forall ((x U)) (= x x))))",
    );
    let reference = reference_reader::Reference::parse(&source).unwrap();
    assert!(!reference.independent_truth(&reference.rows));
    let mut finalizer = MockFinalizer::new(&reference.snapshot);
    let candidate = reference.candidate(&reference.rows);
    let Err(MockFailure::InternalError(rejected)) =
        finalizer.complete(candidate, &control(), EvaluationBudget::default())
    else {
        panic!("false Boolean root must reject the candidate")
    };
    let RejectedOriginal {
        envelope,
        obligation,
        evaluation,
    } = *rejected;
    assert_eq!(
        reference.counterexample(&envelope, &evaluation, obligation.witness.unwrap()),
        ["a"]
    );
    assert!(finalizer.empty());
}
