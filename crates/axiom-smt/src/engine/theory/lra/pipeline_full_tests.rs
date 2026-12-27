use super::*;
use crate::certify::AtomRef;
use crate::query::CheckLimits;

#[derive(Clone, Copy)]
enum BrokenStream {
    MissingIdentity,
    ConflictingIdentity,
    MalformedRup,
    MissingPayload,
    Incomplete,
    RepeatedArithmetic,
}

struct BrokenFull {
    full: Full,
    failure: BrokenStream,
    altered_identities: Rc<std::cell::Cell<usize>>,
}

impl ProofPolicy for BrokenFull {
    type ProofClauses = crate::engine::sat::certificate::ProofIds;
}

impl Mode for BrokenFull {
    fn refute_assertions(&mut self) -> Result<bool, RealArithmeticRefusal> {
        self.full.refute_assertions()
    }

    fn context_mut(&mut self) -> &mut RealArithmeticContext {
        self.full.context_mut()
    }

    fn boolean(&mut self, step: &RealBooleanStep) -> Result<(), RealArithmeticRefusal> {
        self.full.boolean(step)
    }

    fn arithmetic(
        &mut self,
        evidence: &RealArithmeticEvidence,
        clause: &crate::certify::Clause,
    ) -> Result<(), RealArithmeticRefusal> {
        self.full.arithmetic(evidence, clause)?;
        if matches!(self.failure, BrokenStream::RepeatedArithmetic) {
            let physical: Vec<_> = clause
                .iter()
                .map(|literal| {
                    let AtomRef::SatVariable(variable) = literal.atom else {
                        unreachable!()
                    };
                    crate::certify::SatLiteral {
                        variable,
                        positive: literal.positive,
                    }
                })
                .collect();
            let old = self.full.accepted_clause(&physical).unwrap();
            self.full.arithmetic(evidence, clause)?;
            let fresh = self.full.accepted_clause(&physical).unwrap();
            assert_ne!(old, fresh);
            self.full
                .transient(TransientEvidence {
                    site: crate::certify::TransientSite::LearnedClause,
                    clause: Box::new([]),
                    payload: TransientPayload::Delete {
                        clauses: vec![old].into(),
                    },
                })
                .unwrap();
            assert_eq!(self.full.accepted_clause(&physical), Some(fresh));
            self.altered_identities
                .set(self.altered_identities.get() + 1);
        }
        Ok(())
    }

    fn transient(
        &mut self,
        mut evidence: TransientEvidence,
    ) -> Result<(), TransientCertificateFailure> {
        match self.failure {
            BrokenStream::MalformedRup => {
                if let TransientPayload::Rup { hints } = &mut evidence.payload {
                    *hints = Box::new([]);
                }
            }
            BrokenStream::MissingPayload => {
                return Err(TransientCertificateFailure::MISSING_PAYLOAD)
            }
            BrokenStream::Incomplete => {
                return Err(TransientCertificateFailure::incomplete(
                    crate::certify::CertificateIncomplete::CertificationDisabled,
                ))
            }
            BrokenStream::MissingIdentity
            | BrokenStream::ConflictingIdentity
            | BrokenStream::RepeatedArithmetic => (),
        }
        self.full.transient(evidence)
    }

    fn finish(&mut self) -> Result<Answer, RealArithmeticRefusal> {
        self.full.finish()
    }

    fn wants_rup(&self) -> bool {
        self.full.wants_rup()
    }

    fn accepted_clause(
        &self,
        clause: &[crate::certify::SatLiteral],
    ) -> Option<crate::certify::AcceptedClauseId> {
        match self.failure {
            BrokenStream::MissingIdentity => None,
            BrokenStream::ConflictingIdentity if clause.len() > 1 => {
                self.full.accepted_clause(clause).map(|accepted| {
                    self.altered_identities
                        .set(self.altered_identities.get() + 1);
                    crate::certify::AcceptedClauseId::new(accepted.premise, accepted.index + 1)
                })
            }
            _ => self.full.accepted_clause(clause),
        }
    }
}

fn broken_full_run(failure: BrokenStream) -> Run {
    let problem = crate::engine::lra::atoms::loop_tests::parse_problem(
        "broken\tboolean\t2\tL:1,0:0:0,0:0\ta,0;n,0\t0,1\tunsat",
    );
    let control = Rc::new(CheckControl::new(&CheckLimits::default()));
    let input = super::super::integer_join::input(&problem, &control, true, 100)
        .unwrap_or_else(|_| panic!("integer input"));
    let full_control = control.clone();
    check_terms_mode(
        &problem,
        input,
        control,
        100_000,
        false,
        |context| BrokenFull {
            full: Full::new(context, Rc::new(()), full_control),
            failure,
            altered_identities: Rc::new(std::cell::Cell::new(0)),
        },
        runtime::Search::LeastFill(None),
    )
    .unwrap()
}

fn assert_stream_refused(run: Run) {
    assert_eq!(run.raw, SolveResult::Unknown);
    assert!(
        matches!(
            run.answer,
            Answer::Refused(RealArithmeticRefusal::ClauseMismatch)
        ),
        "{run:?}"
    );
    assert!(run.support.is_none());
    assert!(run.unsat_level.is_none());
}

#[test]
fn full_missing_accepted_identity_is_refused_by_the_pipeline() {
    assert_stream_refused(broken_full_run(BrokenStream::MissingIdentity));
}

#[test]
fn full_arithmetic_and_transient_identity_disagreement_is_refused() {
    let problem = crate::engine::lra::atoms::loop_tests::parse_problem(
        "conflicting-identity\tconjunctions\t2\tL:1,0:0:0,0:0;G:1,0:0:0,0:1\ta,0;a,1\t0,1\tunsat",
    );
    let control = Rc::new(CheckControl::new(&CheckLimits::default()));
    let input = super::super::integer_join::input(&problem, &control, true, 100)
        .unwrap_or_else(|_| panic!("integer input"));
    let full_control = control.clone();
    let altered_identities = Rc::new(std::cell::Cell::new(0));
    let observed = altered_identities.clone();
    let run = check_terms_mode(
        &problem,
        input,
        control,
        100_000,
        false,
        |context| BrokenFull {
            full: Full::new(context, Rc::new(()), full_control),
            failure: BrokenStream::ConflictingIdentity,
            altered_identities,
        },
        runtime::Search::LeastFill(None),
    )
    .unwrap();
    assert!(observed.get() > 0);
    assert_stream_refused(run);
}

#[test]
fn full_malformed_rup_is_refused_by_the_pipeline() {
    assert_stream_refused(broken_full_run(BrokenStream::MalformedRup));
}

#[test]
fn full_missing_transient_payload_is_refused_by_the_pipeline() {
    assert_stream_refused(broken_full_run(BrokenStream::MissingPayload));
}

#[test]
fn full_transient_incomplete_remains_incomplete_in_the_pipeline() {
    let run = broken_full_run(BrokenStream::Incomplete);
    assert_eq!(run.raw, SolveResult::Unknown);
    assert!(
        matches!(run.answer, Answer::Incomplete(IncompleteReason::Search(SolveUnknown::Certificate(failure)))
        if failure == TransientCertificateFailure::incomplete(crate::certify::CertificateIncomplete::CertificationDisabled)),
        "{run:?}"
    );
    assert!(run.support.is_none());
    assert!(run.unsat_level.is_none());
}

fn full_run(line: &str) -> (Run, Rc<()>, Rc<CheckControl>) {
    let problem = crate::engine::lra::atoms::loop_tests::parse_problem(line);
    let control = Rc::new(CheckControl::new(&CheckLimits::default()));
    let input = super::super::integer_join::input(&problem, &control, true, 100)
        .unwrap_or_else(|_| panic!("integer input"));
    let binding = Rc::new(());
    let run = check_terms_full(&problem, input, control.clone(), 100_000, binding.clone()).unwrap();
    (run, binding, control)
}

fn full_unsat(line: &str) -> Run {
    let (run, binding, control) = full_run(line);
    assert_eq!(run.raw, SolveResult::Unsat, "{run:?}");
    let Answer::FullUnsat { receipt } = &run.answer else {
        panic!("missing Full receipt: {run:?}");
    };
    assert!(receipt.verifies(&binding, &control));
    assert!(!receipt.verifies(&Rc::new(()), &control));
    assert_eq!(run.support.as_deref(), Some(receipt.support()));
    assert_eq!(run.unsat_level, Some(UnsatEvidenceLevel::Full));
    assert_eq!(run.stats.rejected, 0);
    assert!(run.reason.is_none(), "{run:?}");
    run
}

#[test]
fn full_list_conflict_requires_every_domain_and_exclusion() {
    // Each of three variables must choose 0 or 1 and differ from both
    // others. Extending just one list or dropping one edge restores SAT.
    let line = concat!(
        "lists\tboolean\t3\t",
        "E:1,0,0:0:0,0,0:0;E:1,0,0:0:0,0,0:1;",
        "E:0,1,0:0:0,0,0:0;E:0,1,0:0:0,0,0:1;",
        "E:0,0,1:0:0,0,0:0;E:0,0,1:0:0,0,0:1;",
        "D:1,0,0:0:0,1,0:0;D:1,0,0:0:0,0,1:0;D:0,1,0:0:0,0,1:0\t",
        "a,0;a,1;a,2;a,3;a,4;a,5;a,6;a,7;a,8;|,0,1;|,2,3;|,4,5\t",
        "9,10,11,6,7,8\tunsat"
    );
    let run = full_unsat(line);
    assert_eq!(run.support, Some(vec![0, 1, 2, 3, 4, 5]));
    for sat in [
        line.replace("E:0,0,1:0:0,0,0:1", "E:0,0,1:0:0,0,0:2"),
        line.replace("11,6,7,8", "11,6,7"),
        line.replace("D:1,0,0:0:0,1,0:0", "D:1,0,0:0:0,1,0:1"),
    ] {
        let (run, _, _) = full_run(&sat.replace("\tunsat", "\tsat"));
        assert!(matches!(run.answer, Answer::CheckedSat(_)), "{run:?}");
    }
}

#[test]
fn full_sum_conflict_checks_signs_multiplicity_and_boolean_choices() {
    // a = b + c = b + d + e = 1 makes b + d >= 2 impossible.
    let line = concat!(
        "sums\tboolean\t5\t",
        "G:1,0,0,0,0:0:0,0,0,0,0:0;G:0,1,0,0,0:0:0,0,0,0,0:0;",
        "G:0,0,1,0,0:0:0,0,0,0,0:0;G:0,0,0,1,0:0:0,0,0,0,0:0;",
        "G:0,0,0,0,1:0:0,0,0,0,0:0;E:1,0,0,0,0:0:0,0,0,0,0:1;",
        "E:1,0,0,0,0:0:0,1,1,0,0:0;E:0,0,0,1,1:0:0,0,1,0,0:0;",
        "G:0,1,0,1,0:0:0,0,0,0,0:2;G:0,1,0,0,0:0:0,0,0,0,0:1\t",
        "a,0;a,1;a,2;a,3;a,4;a,5;a,6;a,7;a,8;a,9;|,8,9\t",
        "0,1,2,3,4,5,6,7,8\tunsat"
    );
    let run = full_unsat(line);
    assert_eq!(run.support, Some((0..9).collect()));
    for sat in [
        line.replace("3,4,5,6", "3,5,6"),
        line.replace("G:0,1,0,1,0", "G:0,2,0,1,0"),
        line.replace("6,7,8\t", "6,7,10\t"),
    ] {
        let (run, _, _) = full_run(&sat.replace("\tunsat", "\tsat"));
        assert!(matches!(run.answer, Answer::CheckedSat(_)), "{run:?}");
    }
}

#[test]
fn full_boolean_contradiction_carries_original_support() {
    let run = full_unsat("boolean\tboolean\t2\tL:1,0:0:0,0:0\ta,0;n,0\t0,1\tunsat");
    assert_eq!(run.support, Some(vec![0, 1]));
    assert_eq!(run.stats.conflicts, 0);
}

#[test]
fn full_arithmetic_conflict_uses_the_same_accepted_clause_identity() {
    let run =
        full_unsat("conflict\tconjunctions\t2\tL:1,0:0:0,0:0;G:1,0:0:0,0:1\ta,0;a,1\t0,1\tunsat");
    assert!(run.stats.conflicts > 0);
    assert_eq!(run.support, Some(vec![0, 1]));
}

#[test]
fn bounded_full_context_returns_arithmetic_incomplete_without_a_receipt() {
    let problem = crate::engine::lra::atoms::loop_tests::parse_problem(
        "bounded\tconjunctions\t2\tL:1,0:0:0,0:0;G:1,0:0:0,0:1\ta,0;a,1\t0,1\tunsat",
    );
    let control = Rc::new(CheckControl::new(&CheckLimits::default()));
    let input = super::super::integer_join::input(&problem, &control, true, 100)
        .unwrap_or_else(|_| panic!("integer input"));
    let mut sources = input.boolean_nodes.clone();
    sources.extend(checked::source_nodes(&input, &control).unwrap());
    let assertions: Vec<_> = problem
        .assertions
        .iter()
        .map(|&index| input.boolean_nodes[index])
        .collect();
    let constants: Vec<_> = input
        .variables
        .iter()
        .enumerate()
        .map(|(index, &node)| DeclaredConstant {
            name: format!("x{index}"),
            node,
            sort: input.real,
        })
        .collect();
    let originals = OriginalProblem::capture_with_sources(
        &input.arena.borrow(),
        &constants,
        OriginalRoots {
            assertions: &assertions,
            assumptions: &[],
            sources: &sources,
            lemmas: &[],
        },
        input.real,
        input.boolean,
        &control,
    )
    .unwrap();
    let mut bounded = RealArithmeticContext::new_with_sources(
        originals.nodes().to_vec(),
        originals.roots().clone(),
        input
            .variables
            .iter()
            .map(|&node| originals.symbol_index(node).unwrap())
            .collect(),
        sources
            .iter()
            .map(|&node| originals.node_index(node).unwrap())
            .collect(),
        control.clone(),
        1,
    )
    .unwrap();
    bounded
        .enable_integer_mode(input.integer_vars.clone())
        .unwrap();
    let full_control = control.clone();
    let run = check_terms_mode(
        &problem,
        input,
        control,
        100_000,
        false,
        |_| Full::new(bounded, Rc::new(()), full_control),
        runtime::Search::LeastFill(None),
    )
    .unwrap();
    assert!(
        matches!(
            run.answer,
            Answer::Incomplete(IncompleteReason::ArithmeticBound)
        ),
        "{run:?}"
    );
    assert_eq!(run.stats.refusal, Some(RealArithmeticRefusal::Incomplete));
    assert!(run.support.is_none());
    assert!(run.unsat_level.is_none());
}

#[test]
fn full_mode_preserves_context_stop_and_refuses_invalid_roots() {
    use crate::certify::real_eval::RealRoots;
    use crate::query::CancellationToken;
    for cancelled in [false, true] {
        let control = Rc::new(CheckControl::new(&CheckLimits::default()));
        let context = RealArithmeticContext::new(
            Vec::new(),
            RealRoots {
                assertions: Box::new([]),
                assumptions: Box::new([]),
            },
            Vec::new(),
            control.clone(),
            usize::MAX,
        )
        .unwrap();
        let mut mode = Full::new(context, Rc::new(()), control);
        if cancelled {
            let token = CancellationToken::new();
            mode.context_mut()
                .rebind_control(Rc::new(CheckControl::new(&CheckLimits {
                    timeout: None,
                    cancellation: Some(token.clone()),
                })));
            token.cancel();
        }
        let literal = crate::certify::SatLiteral {
            variable: 0,
            positive: true,
        };
        let expected = if cancelled {
            RealArithmeticRefusal::Stopped(StopReason::Cancelled)
        } else {
            RealArithmeticRefusal::ClauseMismatch
        };
        assert_eq!(
            mode.boolean(&RealBooleanStep::Assertion {
                position: 0,
                literal,
                clause: vec![literal].into_boxed_slice(),
            }),
            Err(expected.clone())
        );
        assert!(matches!(mode.finish(), Err(reason) if reason == expected));
    }
}

#[test]
fn full_disequality_discharges_the_equality_guard() {
    let run = full_unsat("split\tequalities\t2\tD:1,0:0:0,0:0;L:1,0:0:0,0:0;G:1,0:0:0,0:0\ta,0;a,1;a,2\t0,1,2\tunsat");
    assert!(run.stats.splits > 0);
    assert_eq!(run.support, Some(vec![0, 1, 2]));
}

#[test]
fn full_boolean_alternatives_require_every_arithmetic_conflict() {
    let run = full_unsat("alternatives\tboolean\t2\tL:1,0:0:0,0:0;G:1,0:0:0,0:1;L:0,1:0:0,0:0;G:0,1:0:0,0:1\ta,0;a,1;a,2;a,3;&,0,1;&,2,3;|,4,5;n,0;|,0,7\t6,8\tunsat");
    assert!(run.stats.conflicts >= 2);
    assert_eq!(run.support, Some(vec![0]));
}

#[test]
fn full_signed_integer_rounding_is_checked() {
    for line in [
        "strict\tconjunctions\t2\tg:1,0:0:0,0:-1;l:1,0:0:0,0:0\ta,0;a,1\t0,1\tunsat",
        "negated\tconjunctions\t2\tL:1,0:0:0,0:-1;l:1,0:0:0,0:0\ta,0;n,0;a,1\t1,2\tunsat",
    ] {
        full_unsat(line);
    }
}

#[test]
fn full_satisfiable_zero_cycle_never_mints_a_refutation() {
    for line in [
        "zero\tconjunctions\t2\tL:1,-1:0:0,0:0;L:-1,1:0:0,0:0\ta,0;a,1\t0,1\tsat",
        "guard\tboolean\t2\tD:1,0:0:0,0:0;E:1,0:0:0,0:0;E:0,1:0:0,0:1\ta,0;a,1;a,2;|,0,2\t1,3\tsat",
    ] {
        let (run, _, _) = full_run(line);
        assert!(matches!(run.answer, Answer::CheckedSat(_)), "{run:?}");
        assert!(run.support.is_none());
        assert!(run.unsat_level.is_none());
    }
}

#[test]
fn full_mode_refuses_trusted_clauses_and_lemma_roots() {
    let problem = crate::engine::lra::atoms::loop_tests::parse_problem(
        "source\tconjunctions\t2\tL:1,0:0:0,0:0\ta,0\t0,0\tsat",
    );
    for lemma in [false, true] {
        let control = Rc::new(CheckControl::new(&CheckLimits::default()));
        let input = super::super::integer_join::input(&problem, &control, true, 100)
            .unwrap_or_else(|_| panic!("integer input"));
        check_terms_mode(
            &problem,
            input,
            control.clone(),
            100_000,
            false,
            |context| {
                let mut mode = Full::new(context, Rc::new(()), control);
                let literal = crate::certify::SatLiteral {
                    variable: 0,
                    positive: true,
                };
                if lemma {
                    assert!(mode
                        .boolean(&RealBooleanStep::Lemma {
                            position: 0,
                            literal,
                            clause: vec![literal].into_boxed_slice(),
                        })
                        .is_err());
                } else {
                    assert_eq!(
                        mode.transient(TransientEvidence {
                            site: crate::certify::TransientSite::TerminalConflict,
                            clause: Box::new([]),
                            payload: TransientPayload::TrustedLearnedClause,
                        }),
                        Err(TransientCertificateFailure::MISSING_PAYLOAD)
                    );
                }
                mode
            },
            runtime::Search::LeastFill(None),
        )
        .unwrap();
    }
}

#[test]
fn full_stop_at_final_admission_withholds_the_receipt() {
    use std::cell::Cell;
    use std::time::Duration;
    let problem = crate::engine::lra::atoms::loop_tests::parse_problem(
        "stop\tboolean\t2\tL:1,0:0:0,0:0\ta,0;n,0\t0,1\tunsat",
    );
    let run = |deadline: u64| {
        let calls = Rc::new(Cell::new(0u64));
        let clock = calls.clone();
        let control = Rc::new(CheckControl::with_test_clock(
            &CheckLimits {
                timeout: Some(Duration::from_secs(deadline)),
                cancellation: None,
            },
            move || {
                let call = clock.get();
                clock.set(call + 1);
                Duration::from_secs(call)
            },
        ));
        let input = super::super::integer_join::input(&problem, &control, true, 100)
            .unwrap_or_else(|_| panic!("integer input"));
        let result = check_terms_full(&problem, input, control, 100_000, Rc::new(()));
        (result, calls.get())
    };
    let (accepted, polls) = run(u64::MAX);
    assert!(matches!(accepted.unwrap().answer, Answer::FullUnsat { .. }));
    for deadline in polls.saturating_sub(8)..polls {
        let (result, _) = run(deadline);
        match result {
            Ok(run) => assert!(
                !matches!(run.answer, Answer::FullUnsat { .. }),
                "deadline {deadline}: {run:?}"
            ),
            Err(Failure::Original(OriginalError::Stopped(_)))
            | Err(Failure::Arithmetic(RealArithmeticRefusal::Stopped(_))) => (),
            other => panic!("unexpected stop result: {other:?}"),
        }
    }
}

#[test]
fn full_reemitted_arithmetic_survives_deletion_of_previous_identity() {
    let problem = crate::engine::lra::atoms::loop_tests::parse_problem(
        "repeated-proof\tconjunctions\t2\tL:1,0:0:0,0:0;G:1,0:0:0,0:1\ta,0;a,1\t0,1\tunsat",
    );
    let control = Rc::new(CheckControl::new(&CheckLimits::default()));
    let input = super::super::integer_join::input(&problem, &control, true, 100)
        .unwrap_or_else(|_| panic!("integer input"));
    let copies = Rc::new(std::cell::Cell::new(0));
    let observed = copies.clone();
    let full_control = control.clone();
    let run = check_terms_mode(
        &problem,
        input,
        control,
        100_000,
        false,
        |context| BrokenFull {
            full: Full::new(context, Rc::new(()), full_control),
            failure: BrokenStream::RepeatedArithmetic,
            altered_identities: copies,
        },
        runtime::Search::LeastFill(None),
    )
    .unwrap();
    assert!(observed.get() > 0);
    assert_eq!(run.raw, SolveResult::Unsat, "{run:?}");
    assert!(matches!(run.answer, Answer::FullUnsat { .. }), "{run:?}");
    assert_eq!(run.stats.rejected, 0);
    assert_eq!(run.support, Some(vec![0, 1]));
}
