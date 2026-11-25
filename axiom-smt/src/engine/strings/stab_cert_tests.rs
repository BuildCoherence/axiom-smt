use super::*;
use crate::query::CheckLimits;

include!("stab_cert_fault_tests.rs");
include!("stab_cert_allowance_tests.rs");

fn control() -> CheckControl {
    CheckControl::new(&CheckLimits::default())
}
fn budget() -> NfaBudget {
    NfaBudget::new(200_000, 800_000, 1_000_000)
}
fn input(assertions: &str) -> System {
    super::super::stab_reader::read_text(&format!(
        "(set-logic QF_S) (declare-fun x () String) {assertions} (check-sat)"
    ))
    .unwrap()
}
fn certificate(system: &System) -> Certificate {
    let (word, _, cert) =
        super::super::stab_lazy::memberships(system, 0, budget(), &control(), false).unwrap();
    assert!(word.is_none());
    cert.unwrap()
}
fn refused(system: &System, cert: Certificate, reason: Failure) {
    assert!(
        matches!(verify(system, 0, cert, budget(), &control()), Err(Error::Refused(r)) if r == reason)
    );
}

#[test]
fn original_empty_membership_has_a_checked_closure() {
    let system =
        input("(assert (str.in_re x (str.to_re \"a\"))) (assert (not (str.in_re x re.all)))");
    let cert = certificate(&system);
    let checked = verify(&system, 0, cert, budget(), &control()).unwrap();
    assert!(checked.member_count() > 0);
    assert_eq!(checked.variable, 0);
    assert_eq!(checked.memberships.len(), system.memberships.len());
    assert!(matches!(
        super::super::stab::decide_system(&system, budget(), &control()).unwrap(),
        super::super::stab::Answer::Unsat {
            membership_certificate: Some(_),
            ..
        }
    ));
}

#[test]
fn dropped_initial_member_is_refused() {
    let system =
        input("(assert (str.in_re x (str.to_re \"a\"))) (assert (not (str.in_re x re.all)))");
    let mut cert = certificate(&system);
    cert.members.clear();
    refused(&system, cert, Failure::Initial);
}

#[test]
fn all_positive_components_must_accept_for_a_tuple_to_accept() {
    let system =
        input("(assert (str.in_re x (str.to_re \"\"))) (assert (str.in_re x (str.to_re \"a\")))");
    verify(&system, 0, certificate(&system), budget(), &control()).unwrap();
}

#[test]
fn any_forbidden_acceptance_excludes_a_tuple() {
    let system = input("(assert (str.in_re x (str.to_re \"\"))) (assert (not (str.in_re x (re.opt (str.to_re \"a\"))))) (assert (not (str.in_re x (str.to_re \"b\"))))");
    verify(&system, 0, certificate(&system), budget(), &control()).unwrap();
}

#[test]
fn a_successor_missing_from_the_closure_is_refused() {
    let system =
        input("(assert (str.in_re x (str.to_re \"ab\"))) (assert (not (str.in_re x re.all)))");
    let mut cert = certificate(&system);
    cert.members.truncate(1);
    refused(&system, cert, Failure::Successor);
}

#[test]
fn an_accepting_member_is_refused() {
    let system =
        input("(assert (str.in_re x (str.to_re \"a\"))) (assert (not (str.in_re x re.all)))");
    let mut cert = certificate(&system);
    cert.members.push(Tuple {
        positive: vec![1],
        negative: vec![vec![]],
    });
    refused(&system, cert, Failure::Accepting);
}

#[test]
fn evidence_for_another_original_regex_is_refused() {
    let system =
        input("(assert (str.in_re x (str.to_re \"a\"))) (assert (not (str.in_re x re.all)))");
    let other =
        input("(assert (str.in_re x (str.to_re \"b\"))) (assert (not (str.in_re x re.all)))");
    refused(&other, certificate(&system), Failure::Source);
}

#[test]
fn checker_subsumption_requires_smaller_forbidden_sets() {
    let live = control();
    let mut theory = Theory::new(budget(), &live).unwrap();
    let small = Tuple {
        positive: vec![1],
        negative: vec![vec![2]],
    };
    let large = Tuple {
        positive: vec![1],
        negative: vec![vec![0, 2]],
    };
    let left = Cover::new(vec![small.clone()], &mut theory).unwrap();
    let right = Cover::new(vec![large], &mut theory).unwrap();
    assert!(covered(&right.rows[0], &left, &mut theory).unwrap());
    assert!(!covered(&small, &right, &mut theory).unwrap());
    let alien = Tuple {
        positive: vec![0],
        negative: vec![vec![2]],
    };
    assert!(!covered(&alien, &left, &mut theory).unwrap());
}

#[test]
fn inverted_subsumption_cannot_certify_a_satisfiable_membership() {
    use super::super::stab_cert_format::Term;
    let system = input(
        "(assert (str.in_re x (str.to_re \"\"))) (assert (not (str.in_re x (str.to_re \"a\"))))",
    );
    assert!(super::super::stab_solve::recheck_witness(
        &system,
        &[(0, vec![])],
        budget(),
        &control()
    )
    .unwrap());
    let cert = Certificate {
        terms: vec![Term::Empty, Term::Epsilon, Term::All, Term::Class(97, 97)],
        words: vec![],
        components: vec![(vec![1], true), (vec![3], false)],
        members: vec![Tuple {
            positive: vec![1],
            negative: vec![vec![1, 3]],
        }],
    };
    refused(&system, cert, Failure::Initial);
}

#[test]
fn checked_context_keeps_its_variable_and_assertion_occurrence() {
    let mut system = input("(assert (str.in_re x re.none))");
    system.nvars = 2;
    system.memberships[0].var = 1;
    system.memberships[0].idx = 41;
    system.memberships.push(super::super::stab::Membership {
        idx: 99,
        var: 0,
        expr: RegExpr::All,
        positive: true,
    });
    let (_, _, cert) =
        super::super::stab_lazy::memberships(&system, 1, budget(), &control(), false).unwrap();
    let cert = cert.unwrap();
    let checked = verify(&system, 1, cert.clone(), budget(), &control()).unwrap();
    assert_eq!(checked.variable, 1);
    assert_eq!(checked.memberships.len(), 1);
    assert_eq!(checked.memberships[0].var, 1);
    assert_eq!(checked.memberships[0].idx, 41);
    assert_eq!(checked.memberships[0].expr, RegExpr::None);
    refused(&system, cert, Failure::Source);
}

#[test]
fn checker_work_bound_is_not_an_empty_language() {
    let system =
        input("(assert (str.in_re x (str.to_re \"ab\"))) (assert (not (str.in_re x re.all)))");
    let cert = certificate(&system);
    assert!(matches!(
        verify(&system, 0, cert, NfaBudget::new(200, 200, 1), &control()),
        Err(Error::Construction(NfaError::Incomplete { .. }))
    ));
}

#[test]
fn checker_charges_work_states_and_successor_edges() {
    use super::super::stab_cert_terms::Expr;
    use crate::engine::nfa::NfaBound;
    let live = control();
    let mut work = Theory::new(NfaBudget::new(100, 100, 2), &live).unwrap();
    assert!(matches!(
        work.charge(4),
        Err(Error::Construction(NfaError::Incomplete {
            bound: NfaBound::Work,
            ..
        }))
    ));
    let mut states = Theory::new(NfaBudget::new(1, 100, 100), &live).unwrap();
    assert!(matches!(
        states.make(Expr::Char(97, 97)),
        Err(Error::Construction(NfaError::Incomplete {
            bound: NfaBound::States,
            ..
        }))
    ));
    let mut edges = Theory::new(NfaBudget::new(100, 0, 100), &live).unwrap();
    assert!(matches!(
        edges.edge(),
        Err(Error::Construction(NfaError::Incomplete {
            bound: NfaBound::Edges,
            ..
        }))
    ));
}

#[test]
fn checker_stop_precedes_even_the_first_allocation_bound() {
    use crate::query::CancellationToken;
    let token = CancellationToken::new();
    token.cancel();
    let stopped = CheckControl::new(&CheckLimits {
        timeout: None,
        cancellation: Some(token),
    });
    assert!(matches!(
        Theory::new(NfaBudget::new(0, 0, 0), &stopped),
        Err(Error::Construction(NfaError::Stopped(_)))
    ));
}

#[test]
fn empty_positive_choices_do_not_expand_forbidden_loops() {
    use super::super::stab_cert_terms::Expr;
    let live = control();
    let mut theory = Theory::new(NfaBudget::new(10_000, 10_000, 3_000), &live).unwrap();
    let a = theory.make(Expr::Char(97, 97)).unwrap();
    let b = theory.make(Expr::Char(98, 98)).unwrap();
    let mut loops = Vec::new();
    for upper in 1..=300 {
        loops.push(theory.make(Expr::Count(a, 0, upper)).unwrap());
    }
    let forbidden = theory.make(Expr::Or(loops)).unwrap();
    let tuple = Tuple {
        positive: vec![a, b, forbidden],
        negative: vec![vec![forbidden]],
    };
    successors(&tuple, &Cover::default(), &mut theory).unwrap();
}

#[test]
fn malformed_term_references_are_refused() {
    let system = input("(assert (str.in_re x re.none))");
    let mut cert = certificate(&system);
    cert.terms
        .push(super::super::stab_cert_format::Term::Comp(cert.terms.len()));
    refused(&system, cert, Failure::Payload);
}

#[test]
fn a_failed_or_missing_certificate_cannot_become_an_empty_decision() {
    use super::super::stab_lazy::{check_membership_result, MembershipDecision};
    let system =
        input("(assert (str.in_re x (str.to_re \"a\"))) (assert (not (str.in_re x re.all)))");
    let mut cert = certificate(&system);
    cert.members.clear();
    assert!(matches!(
        check_membership_result(&system, 0, None, Some(cert), budget(), &control()).unwrap(),
        MembershipDecision::Refused(Failure::Initial)
    ));
    assert!(matches!(
        check_membership_result(&system, 0, None, None, budget(), &control()).unwrap(),
        MembershipDecision::Refused(Failure::Payload)
    ));
}

#[test]
fn a_checker_bound_is_a_typed_certificate_refusal() {
    use super::super::stab_lazy::{check_membership_result, MembershipDecision};
    let system = input("(assert (str.in_re x re.none))");
    let cert = certificate(&system);
    assert!(matches!(
        check_membership_result(
            &system,
            0,
            None,
            Some(cert),
            NfaBudget::new(100, 100, 1),
            &control()
        )
        .unwrap(),
        MembershipDecision::Refused(Failure::Budget {
            bound: crate::engine::nfa::NfaBound::Work,
            ..
        })
    ));
}

#[test]
fn failed_certificate_remains_typed_unknown_on_the_kernel_path() {
    use super::super::stab::{decide_system_using, Answer, IncompleteReason};
    use super::super::stab_lazy::{check_membership_result, MembershipDecision};
    use super::super::stab_solve::IndependentFailure;
    let system =
        input("(assert (str.in_re x (str.to_re \"a\"))) (assert (not (str.in_re x re.all)))");
    let answer = decide_system_using(&system, budget(), &control(), |system, budget, live| {
        let mut cert = certificate(system);
        cert.members.clear();
        match check_membership_result(system, 0, None, Some(cert), budget, live)? {
            MembershipDecision::Refused(reason) => Ok(Err(IndependentFailure::Certificate(reason))),
            MembershipDecision::Empty(checked) => Ok(Err(IndependentFailure::Empty(0, checked))),
            MembershipDecision::Word(word) => Ok(Ok(vec![(0, word)])),
        }
    })
    .unwrap();
    assert!(matches!(
        answer,
        Answer::Incomplete(IncompleteReason::CertificateRecheck(Failure::Initial))
    ));
}

#[test]
fn a_memory_refusal_inside_the_kernel_is_latched_on_the_checks_control() {
    use super::super::stab::{decide_system_using, Answer};
    use crate::check_control::{ResourceKind, StopReason};
    let memory = StopReason::ResourceExhausted(ResourceKind::Memory);
    let system = input("(assert (str.in_re x (str.to_re \"a\")))");
    let live = control();
    let answer = decide_system_using(&system, budget(), &live, |_, _, _| {
        Err(crate::engine::nfa::NfaError::Stopped(memory))
    })
    .unwrap();
    assert!(matches!(answer, Answer::Stopped));
    assert_eq!(live.poll(), Err(memory));
}

#[test]
fn contradictory_shared_residuals_cover_without_a_member() {
    let system = input(
        "(assert (str.in_re x (str.to_re \"a\"))) (assert (not (str.in_re x (str.to_re \"a\"))))",
    );
    let cert = certificate(&system);
    assert!(cert.members.is_empty());
    assert_eq!(
        verify(&system, 0, cert, budget(), &control())
            .unwrap()
            .member_count(),
        0
    );
}

#[test]
fn component_polarities_and_dimensions_are_checked() {
    let system =
        input("(assert (str.in_re x (str.to_re \"a\"))) (assert (not (str.in_re x re.all)))");
    let mut cert = certificate(&system);
    cert.components[0].1 = false;
    refused(&system, cert, Failure::Source);
    let mut cert = certificate(&system);
    cert.components[0].0.clear();
    refused(&system, cert, Failure::Source);
    let mut cert = certificate(&system);
    cert.members[0].negative.clear();
    refused(&system, cert, Failure::Payload);
}

#[test]
fn malformed_guards_offsets_and_unbound_nfa_states_are_refused() {
    use super::super::stab_cert_format::Term;
    let system =
        input("(assert (str.in_re x (str.to_re \"ab\"))) (assert (not (str.in_re x re.all)))");
    for term in [
        Term::Class(2, 1),
        Term::Class(0, 196608),
        Term::Word(0, usize::MAX),
        Term::Word(0, 2),
        Term::State(0, 0),
    ] {
        let mut cert = certificate(&system);
        cert.terms.push(term);
        refused(&system, cert, Failure::Payload);
    }
}

#[test]
fn minterms_cover_the_alphabet_and_nullable_prefix_guards() {
    use super::super::stab_cert_terms::Expr;
    let live = control();
    let mut theory = Theory::new(budget(), &live).unwrap();
    let a = theory.make(Expr::Char(97, 98)).unwrap();
    let b = theory.make(Expr::Char(100, 100)).unwrap();
    let seq = theory.make(Expr::Seq(vec![a, b])).unwrap();
    assert_eq!(theory.partition(&[seq]).unwrap(), vec![0, 97, 99, 196608]);
    let nullable = theory.make(Expr::Or(vec![1, a])).unwrap();
    let seq = theory.make(Expr::Seq(vec![nullable, b])).unwrap();
    assert_eq!(
        theory.partition(&[seq]).unwrap(),
        vec![0, 97, 99, 100, 101, 196608]
    );
}

#[test]
fn nested_boolean_cycles_and_nullable_loops_have_closed_certificates() {
    for expression in [
        "(re.comp (re.union (re.++ (re.* re.allchar) (str.to_re \"a\")) (re.++ (re.* re.allchar) (str.to_re \"b\"))))",
        "(re.++ (re.comp (str.to_re \"a\")) (re.opt (str.to_re \"b\")))",
        "(re.* (re.inter (re.comp (str.to_re \"a\")) (re.opt (str.to_re \"b\"))))",
        "((_ re.loop 2 5) (re.opt (str.to_re \"ab\")))",
        "(re.+ (re.comp (re.comp (str.to_re \"ab\"))))",
        "(re.* re.none)",
        "(str.to_re \"\")",
        "(re.opt re.none)",
        "(re.* (re.* (str.to_re \"ab\")))",
        "(re.* (re.inter (re.inter (re.opt (str.to_re \"a\")) (re.opt (str.to_re \"b\"))) (re.opt (str.to_re \"c\"))))",
        "(re.++ (re.union re.none (str.to_re \"ab\")) (str.to_re \"\"))",
        "(re.++ (re.union re.all (str.to_re \"ab\")) (str.to_re \"b\"))",
        "(re.++ (re.inter re.all (str.to_re \"ab\")) (str.to_re \"\"))",
        "(re.++ (re.inter re.none (str.to_re \"ab\")) (re.comp (str.to_re \"b\")))",
        "((_ re.loop 0 3) re.none)",
        "((_ re.loop 2 3) re.none)",
        "((_ re.loop 0 0) re.all)",
        "(re.comp (re.++ re.allchar re.all))",
        "(re.++ (re.comp (re.++ re.allchar re.all)) (str.to_re \"a\"))",
        "(re.* (re.union (str.to_re \"a\") (str.to_re \"b\") (str.to_re \"c\")))",
        "(re.* (re.++ (str.to_re \"a\") (str.to_re \"b\") (str.to_re \"c\")))",
        "(re.* (re.inter (str.to_re \"a\") (str.to_re \"a\")))",
        "(re.* (re.union (str.to_re \"a\") (str.to_re \"a\")))",
    ] {
        let system = input(&format!("(assert (str.in_re x {expression})) (assert (not (str.in_re x re.all)))"));
        let cert = certificate(&system);
        verify(&system, 0, cert, budget(), &control()).unwrap();
    }
}

#[test]
fn certificate_profile() {
    let Ok(path) = std::env::var("STRSTAB_CERT_PROFILE") else {
        return;
    };
    let system =
        super::super::stab_reader::read_text(&std::fs::read_to_string(path).unwrap()).unwrap();
    let mut report = String::new();
    for work in [10_000, 100_000, 1_000_000] {
        let budget = NfaBudget::new(200_000, 800_000, work);
        let result = super::super::stab_lazy::memberships(&system, 0, budget, &control(), false);
        match result {
            Ok((word, _, Some(cert))) => {
                report.push_str(&format!(
                    "work={work} word={word:?} terms={} members={}\n",
                    cert.terms.len(),
                    cert.members.len()
                ));
                let live = control();
                let mut theory = Theory::new(budget, &live).unwrap();
                report.push_str(&format!(
                    "payload={:?}\n",
                    theory.payload(&cert).map(|ids| ids.len())
                ));
                report.push_str(&format!(
                    "originals={:?}\n",
                    originals(&system, 0, &mut theory).map(|ids| ids.len())
                ));
                report.push_str(&format!(
                    "check={:?}\n",
                    verify(&system, 0, cert, budget, &control()).map(|c| c.member_count())
                ));
            }
            Ok((word, _, _)) => {
                report.push_str(&format!("work={work} word={word:?} no certificate\n"))
            }
            Err(e) => report.push_str(&format!("work={work} search={e:?}\n")),
        }
    }
    std::fs::write(std::env::var("STRSTAB_CERT_PROFILE_OUT").unwrap(), report).unwrap();
}

#[test]
fn checker_polls_after_entering_successor_computation() {
    use std::cell::Cell;
    use std::rc::Rc;
    use std::time::Duration;
    let calls = Rc::new(Cell::new(0));
    let seen = calls.clone();
    let stop_at = Rc::new(Cell::new(u32::MAX));
    let deadline = stop_at.clone();
    let live = CheckControl::with_test_clock(
        &CheckLimits {
            timeout: Some(Duration::from_secs(1)),
            cancellation: None,
        },
        move || {
            seen.set(seen.get() + 1);
            Duration::from_secs(u64::from(seen.get() >= deadline.get()))
        },
    );
    let mut theory = Theory::new(budget(), &live).unwrap();
    let mut roots = Vec::new();
    for c in 0..10 {
        roots.push(
            theory
                .make(super::super::stab_cert_terms::Expr::Char(c, c))
                .unwrap(),
        );
    }
    let before = calls.get();
    stop_at.set(before + 5);
    let tuple = Tuple {
        positive: roots,
        negative: vec![],
    };
    assert!(matches!(
        successors(&tuple, &Cover::default(), &mut theory),
        Err(Error::Construction(NfaError::Stopped(_)))
    ));
    assert!(calls.get() > before);
}

#[test]
fn checker_residuals_match_original_word_membership() {
    use super::super::RegExpr as R;
    use crate::regular_language::CodePoint;
    let point = |n| CodePoint::new(n).unwrap();
    let atoms = vec![
        R::None,
        R::All,
        R::AllChar,
        R::ToRe { word: vec![] },
        R::ToRe {
            word: vec![point(97), point(98)],
        },
        R::Range {
            lo: point(97),
            hi: point(98),
        },
        R::Range {
            lo: point(98),
            hi: point(97),
        },
    ];
    let mut exprs = atoms.clone();
    for a in &atoms {
        for b in &atoms {
            exprs.extend([
                R::Union {
                    e0: Box::new(a.clone()),
                    e1: Box::new(b.clone()),
                },
                R::Inter {
                    e0: Box::new(a.clone()),
                    e1: Box::new(b.clone()),
                },
                R::Diff {
                    e0: Box::new(a.clone()),
                    e1: Box::new(b.clone()),
                },
                R::Concat {
                    e0: Box::new(a.clone()),
                    e1: Box::new(b.clone()),
                },
            ]);
        }
        exprs.extend([
            R::Comp(Box::new(a.clone())),
            R::Star(Box::new(a.clone())),
            R::Plus(Box::new(a.clone())),
            R::Opt(Box::new(a.clone())),
            R::Pow {
                base: Box::new(a.clone()),
                exponent: 2,
            },
            R::Loop {
                base: Box::new(a.clone()),
                lower: 1,
                upper: 3,
            },
            R::Loop {
                base: Box::new(a.clone()),
                lower: 3,
                upper: 1,
            },
            R::Loop {
                base: Box::new(a.clone()),
                lower: 0,
                upper: 2,
            },
            R::Pow {
                base: Box::new(a.clone()),
                exponent: 0,
            },
            R::Star(Box::new(R::Star(Box::new(a.clone())))),
            R::Comp(Box::new(R::Comp(Box::new(a.clone())))),
        ]);
    }
    for a in &atoms {
        for b in &atoms {
            exprs.push(R::Comp(Box::new(R::Union {
                e0: Box::new(a.clone()),
                e1: Box::new(b.clone()),
            })));
            exprs.push(R::Concat {
                e0: Box::new(R::Comp(Box::new(a.clone()))),
                e1: Box::new(R::Opt(Box::new(b.clone()))),
            });
        }
    }
    for expr in exprs {
        let mut words = vec![vec![]];
        for a in [0, 97, 98, 196607] {
            words.push(vec![a]);
            for b in [0, 97, 98, 196607] {
                words.push(vec![a, b]);
            }
        }
        for a in [97, 98] {
            for b in [97, 98] {
                for c in [97, 98] {
                    words.push(vec![a, b, c]);
                    for d in [97, 98] {
                        words.push(vec![a, b, c, d]);
                    }
                }
            }
        }
        for raw in words {
            let word: Vec<_> = raw.into_iter().map(point).collect();
            let live = control();
            let mut theory = Theory::new(budget(), &live).unwrap();
            let root = theory.original(&expr).unwrap();
            let mut residuals = vec![root];
            for c in &word {
                let mut next = Vec::new();
                for root in residuals {
                    next.extend(theory.step(root, c.as_u32()).unwrap());
                }
                next.sort_unstable();
                next.dedup();
                residuals = next;
            }
            let found = residuals.iter().any(|&id| theory.epsilon[id]);
            let expected =
                super::super::stab_validate::membership(&expr, &word, budget(), &live).unwrap();
            assert_eq!(found, expected, "{expr:?}, {word:?}");
        }
    }
}
