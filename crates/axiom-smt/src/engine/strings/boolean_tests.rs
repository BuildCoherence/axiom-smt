//! The Boolean layer: the skeleton it reads, its answers, and the checker
//! of its refutations.

use super::*;
use crate::certify::{
    AcceptedClauseId, SatLiteral, TransientCertificateSink, TransientEvidence, TransientPayload,
    TransientSite,
};
use crate::engine::strings::boolean_check::ClosureRefusal;
use crate::engine::strings::stab_reader::lowered_text;
use crate::query::CheckLimits;

fn live() -> Rc<CheckControl> {
    Rc::new(CheckControl::new(&CheckLimits::default()))
}

fn answer(script: &str) -> ScriptAnswer {
    let lowered = lowered_text(script).unwrap();
    super::super::driver::decide_lowered(&lowered, &live()).unwrap()
}

const BX: &str = "(declare-const b Bool)(declare-const x String)(declare-const y String)";

#[test]
fn the_skeleton_reads_free_booleans_connectives_and_atoms() {
    let lowered = lowered_text(&format!(
        "{BX}(assert (or b (= x \"a\")))(assert (=> b (str.in_re y (re.* (str.to_re \"a\")))))\
         (assert (xor b (not (= x y))))(assert (ite b (= x \"c\") (distinct x y)))(check-sat)"
    ))
    .unwrap();
    let skeleton = skeleton(&lowered).unwrap();
    let atoms: Vec<(String, bool)> = skeleton
        .atoms
        .iter()
        .map(|atom| (format!("{:?}", atom.positive), atom.negative.is_some()))
        .collect();
    assert_eq!(atoms.len(), 4, "{atoms:?}");
    // A disequation of a variable and a literal is queried as a negative
    // membership; one of two variables is left to the original check.
    assert!(atoms[0].1 && !atoms[2].1 && atoms[3].1, "{atoms:?}");
    assert!(skeleton.booleans.contains_key(&0));
}

#[test]
fn the_skeleton_refuses_terms_it_does_not_abstract() {
    for (assertion, reason) in [
        (
            "(declare-const n Int)(assert (= x \"a\"))",
            "a declaration with the sort Int",
        ),
        (
            "(assert (= (str.len x) 1))",
            "a term that is not a concatenation",
        ),
        (
            "(assert (str.in_re (str.++ x y) re.all))",
            "a membership of a term",
        ),
        (
            "(assert (= x (ite b y \"a\")))",
            "a term that is not a concatenation",
        ),
        (
            "(assert (str.contains x y))",
            "a Boolean structure over str.contains",
        ),
    ] {
        let lowered = lowered_text(&format!("{BX}{assertion}(check-sat)")).unwrap();
        let refused = skeleton(&lowered).unwrap_err();
        assert!(refused.starts_with(reason), "{assertion}: {refused}");
    }
}

#[test]
fn free_booleans_and_connectives_are_decided() {
    for (assertions, expected) in [
        ("(assert b)(assert (= x \"a\"))", ScriptAnswer::Sat),
        ("(assert (not b))(assert (= x \"a\"))", ScriptAnswer::Sat),
        (
            "(assert (= b (= x \"a\")))(assert (str.in_re x (str.to_re \"a\")))",
            ScriptAnswer::Sat,
        ),
        (
            "(assert (or b (str.in_re x re.none)))(assert (not b))",
            ScriptAnswer::Unsat,
        ),
        (
            "(assert (or (str.in_re x (str.to_re \"a\")) (str.in_re x (str.to_re \"b\"))))\
             (assert (str.in_re x (str.to_re \"c\")))",
            ScriptAnswer::Unsat,
        ),
        (
            "(assert (ite b (str.in_re x re.none) (= x y)))(assert b)",
            ScriptAnswer::Unsat,
        ),
        (
            "(assert (not (= x \"a\")))(assert (str.in_re x (str.to_re \"a\")))",
            ScriptAnswer::Unsat,
        ),
        (
            "(assert (not (= x y)))(assert (str.in_re x (str.to_re \"a\")))",
            ScriptAnswer::Sat,
        ),
        ("(assert b)(assert (not b))", ScriptAnswer::Unsat),
    ] {
        assert_eq!(
            answer(&format!("{BX}{assertions}(check-sat)")),
            expected,
            "{assertions}"
        );
    }
}

#[test]
fn an_assignment_the_kernels_do_not_refute_is_never_an_unsat() {
    // Every model of the relaxed query makes the left-out disequation false:
    // the assignment is blocked without a justification.
    let script = format!(
        "{BX}(assert (not (= (str.++ x y) (str.++ y x))))(assert (str.in_re x (re.* (str.to_re \"a\"))))\
         (assert (str.in_re y (re.* (str.to_re \"a\"))))(check-sat)"
    );
    let lowered = lowered_text(&script).unwrap();
    let skeleton = skeleton(&lowered).unwrap();
    let result = search(&lowered, &skeleton, &live()).unwrap();
    let ScriptAnswer::Unknown(UnknownWhy::Boolean(reason)) = result else {
        panic!("{result:?}");
    };
    assert!(
        reason.starts_with("an assignment the kernels did not refute"),
        "{reason}"
    );
    assert_eq!(answer(&script), ScriptAnswer::Unsat);
}

#[test]
fn a_planted_false_original_vetoes_a_boolean_sat() {
    let script = format!("{BX}(assert b)(assert (= x \"a\"))(check-sat)");
    super::super::driver::PLANTED.with(|planted| planted.set(true));
    let planted = answer(&script);
    super::super::driver::PLANTED.with(|planted| planted.set(false));
    assert!(
        matches!(&planted, ScriptAnswer::Unknown(UnknownWhy::Boolean(reason)) if reason.contains("vetoed")),
        "{planted:?}"
    );
}

#[test]
fn a_stopped_check_answers_with_its_stop() {
    // The last script is refuted by its skeleton alone: the round's own poll
    // is the only one before an answer.
    for assertions in [
        "(assert b)(assert (= x \"a\"))",
        "(assert b)",
        "(assert b)(assert (not b))",
    ] {
        let lowered = lowered_text(&format!("{BX}{assertions}(check-sat)")).unwrap();
        let stopped = Rc::new(CheckControl::with_test_clock(
            &CheckLimits {
                timeout: Some(std::time::Duration::ZERO),
                ..CheckLimits::default()
            },
            || std::time::Duration::from_millis(1),
        ));
        let skeleton = skeleton(&lowered).unwrap();
        let answer = search(&lowered, &skeleton, &stopped).unwrap();
        assert!(
            matches!(answer, ScriptAnswer::Stopped(_)),
            "{assertions}: {answer:?}"
        );
    }
}

#[test]
fn nonconstant_predicates_are_available_beside_boolean_declarations() {
    assert_eq!(
        answer(&format!(
            "{BX}(assert (str.contains x y))(assert b)(check-sat)"
        )),
        ScriptAnswer::Sat
    );
}

fn sat(clause: &[Lit]) -> Vec<SatLiteral> {
    clause.iter().copied().map(SatLiteral::from).collect()
}

fn rup(
    sink: &mut RefutationSink,
    clause: &[Lit],
    hints: &[AcceptedClauseId],
) -> Result<(), crate::certify::TransientCertificateFailure> {
    sink.check_transient(TransientEvidence {
        site: TransientSite::LearnedClause,
        clause: sat(clause).into_boxed_slice(),
        payload: TransientPayload::Rup {
            hints: hints.to_vec().into_boxed_slice(),
        },
    })
}

fn handle(sink: &RefutationSink, clause: &[Lit]) -> AcceptedClauseId {
    sink.accepted_clause(&sat(clause)).unwrap()
}

#[test]
fn the_checker_accepts_reverse_unit_propagation_to_the_empty_clause() {
    let (x, y) = (Var(0).pos(), Var(1).pos());
    let mut sink = RefutationSink::new(vec![None; 4]);
    for clause in [vec![x], vec![!x, y], vec![!y]] {
        sink.seed_input(&clause);
    }
    let hints = [handle(&sink, &[x]), handle(&sink, &[!x, y])];
    rup(&mut sink, &[y], &hints).unwrap();
    assert!(!sink.receipt().borrow().refutes());
    let hints = [handle(&sink, &[y]), handle(&sink, &[!y])];
    rup(&mut sink, &[], &hints).unwrap();
    assert!(sink.receipt().borrow().refutes());
}

#[test]
fn the_checker_refuses_a_step_that_is_not_reverse_unit_propagation() {
    let (x, y) = (Var(0).pos(), Var(1).pos());
    let mut sink = RefutationSink::new(vec![None; 4]);
    sink.seed_input(&[x, y]);
    // The premise is not unit under the negated clause.
    let premise = handle(&sink, &[x, y]);
    assert!(rup(&mut sink, &[], &[premise]).is_err());
    for payload in [
        TransientPayload::TrustedLearnedClause,
        TransientPayload::Theory(None),
    ] {
        assert!(sink
            .check_transient(TransientEvidence {
                site: TransientSite::LearnedClause,
                clause: Box::new([]),
                payload,
            })
            .is_err());
    }
    assert!(!sink.receipt().borrow().terminal);
}

#[test]
fn a_deleted_seed_is_no_longer_a_premise() {
    let x = Var(0).pos();
    let mut sink = RefutationSink::new(vec![None; 2]);
    sink.seed_input(&[x]);
    sink.seed_input(&[!x]);
    let hints = [handle(&sink, &[x]), handle(&sink, &[!x])];
    sink.check_transient(TransientEvidence {
        site: TransientSite::LearnedClause,
        clause: Box::new([]),
        payload: TransientPayload::Delete {
            clauses: vec![hints[0]].into_boxed_slice(),
        },
    })
    .unwrap();
    assert!(rup(&mut sink, &[], &hints).is_err());
    assert!(!sink.receipt().borrow().refutes());
}

#[test]
fn an_unjustified_seed_leaves_no_refutation() {
    let x = Var(0).pos();
    let mut sink = RefutationSink::new(vec![None; 2]);
    sink.seed_input(&[x]);
    sink.seed_unjustified(&[!x]);
    let hints = [handle(&sink, &[x]), handle(&sink, &[!x])];
    rup(&mut sink, &[], &hints).unwrap();
    let receipt = sink.receipt();
    assert!(receipt.borrow().terminal && !receipt.borrow().refutes());
}

/// A checked closure of the membership `x` in the empty language, the
/// query literal standing for it, and a sink that knows its shape.
fn closure() -> (super::super::stab_cert::Checked, Lit, RefutationSink) {
    let query =
        lowered_text("(declare-const x String)(assert (str.in_re x re.none))(check-sat)").unwrap();
    let problem = problem_of(&query).unwrap();
    let Ok(StringDecision::Unsat(StringUnsat::Stab { certificate, .. })) =
        decide_problem(&problem, &live())
    else {
        panic!("no closure");
    };
    let literal = Var(1).pos();
    let strings: FxHashMap<&str, u32> = [("x", 0)].into_iter().collect();
    let mut shapes = vec![None; 4];
    shapes[literal.index()] = shape(&query.assertions[0], &strings);
    (certificate, literal, RefutationSink::new(shapes))
}

#[test]
fn a_closure_clause_is_seeded_only_as_the_clause_its_closure_justifies() {
    let (certificate, literal, mut sink) = closure();
    let other = Var(0).pos();
    for (clause, query, refusal) in [
        (vec![], vec![literal], ClosureRefusal::Mismatch),
        (
            vec![!literal, other],
            vec![literal],
            ClosureRefusal::Mismatch,
        ),
        (vec![!other], vec![other], ClosureRefusal::Membership),
        (vec![!literal], vec![], ClosureRefusal::Position),
    ] {
        assert_eq!(
            sink.seed_closure(&clause, &certificate, &query),
            Err(refusal),
            "{clause:?}"
        );
    }
    assert_eq!(sink.receipt().borrow().closures, 0);
    sink.seed_closure(&[!literal], &certificate, &[literal])
        .unwrap();
    assert_eq!(sink.receipt().borrow().closures, 1);
}

#[test]
fn a_matched_closure_without_checked_query_facts_stays_unjustified() {
    let (certificate, literal, mut sink) = closure();
    assert_eq!(
        sink.seed_unjustified_closure(&[], &certificate, &[literal]),
        Err(ClosureRefusal::Mismatch)
    );
    assert_eq!(sink.receipt().borrow().unjustified, 0);
    sink.seed_input(&[literal]);
    sink.seed_unjustified_closure(&[!literal], &certificate, &[literal])
        .unwrap();
    let hints = [handle(&sink, &[literal]), handle(&sink, &[!literal])];
    rup(&mut sink, &[], &hints).unwrap();
    let receipt = sink.receipt();
    let receipt = receipt.borrow();
    assert!(receipt.terminal);
    assert_eq!(receipt.closures, 0);
    assert_eq!(receipt.unjustified, 1);
    assert!(!receipt.refutes());
}

#[test]
fn a_refutation_is_published_only_with_a_live_control_and_every_seed_checked() {
    let accepted = Receipt {
        terminal: true,
        ..Receipt::default()
    };
    let admitted = || true;
    assert_eq!(
        checked_refutation(&accepted, true, &live(), admitted),
        Some(ScriptAnswer::Unsat)
    );
    assert_eq!(
        checked_refutation(&Receipt::default(), true, &live(), admitted),
        None
    );
    let unchecked = Receipt {
        unjustified: 1,
        ..accepted.clone()
    };
    assert_eq!(
        checked_refutation(&unchecked, true, &live(), admitted),
        None
    );
    assert_eq!(checked_refutation(&accepted, true, &live(), || false), None);
    let stopped = CheckControl::new(&CheckLimits {
        timeout: Some(std::time::Duration::ZERO),
        ..CheckLimits::default()
    });
    assert!(matches!(
        checked_refutation(&accepted, true, &stopped, admitted),
        Some(ScriptAnswer::Stopped(_))
    ));
    assert!(matches!(
        checked_refutation(&accepted, true, &stopped, || false),
        Some(ScriptAnswer::Stopped(_))
    ));
    assert!(matches!(
        checked_refutation(&accepted, false, &stopped, || false),
        Some(ScriptAnswer::Stopped(_))
    ));
}

#[test]
fn a_simple_skeleton_requires_source_gates_and_bound_theory_queries() {
    let lowered = super::super::script::lower_script(
        "(declare-const b Bool)(declare-const x String)(assert (ite b (= x \"a\") (xor b (= x \"b\"))))",
        &live(),
    ).unwrap();
    let skeleton = skeleton(&lowered).unwrap();
    assert_eq!(reductions::check(&lowered, &skeleton, &live()), Ok(()));
    let mut changed = skeleton.clone();
    changed.evidence.roots.clear();
    assert!(reductions::check(&lowered, &changed, &live()).is_err());
    let mut changed = skeleton.clone();
    changed.evidence.gates.clear();
    assert!(reductions::check(&lowered, &changed, &live()).is_err());
    let atom = &skeleton.atoms[0];
    let mut query = Lowered {
        reglan: None,
        declarations: lowered.declarations.clone(),
        assertions: vec![atom.positive.clone()],
        originals: None,
    };
    assert!(bound_query(&skeleton, &query, &[atom.var.pos()]));
    assert!(!bound_query(&skeleton, &query, &[atom.var.neg()]));
    query.assertions.clear();
    assert!(!bound_query(&skeleton, &query, &[atom.var.pos()]));
    assert_eq!(
        checked_refutation(
            &Receipt {
                terminal: true,
                ..Receipt::default()
            },
            false,
            &live(),
            || false
        ),
        None
    );
}

#[test]
fn free_positions_have_distinct_letters_for_all_input_variables() {
    use super::super::length::fixed::{fixed_words, FixedInput};
    let declarations = (0..80)
        .map(|i| format!("(declare-const s{i} String)"))
        .collect::<String>();
    let lowered = lowered_text(&format!("{declarations}(assert true)(check-sat)")).unwrap();
    let fresh = fresh_letters(&lowered);
    let input = FixedInput {
        lengths: &vec![1; 80],
        automata: &vec![crate::regular_language::Nfa::universal().nfa().clone(); 80],
        constrained: &[false; 80],
        equations: &[],
        fresh: &fresh,
    };
    let words = fixed_words(&input, &super::super::driver::LENGTH_BUDGETS, &live()).unwrap();
    let distinct: FxHashSet<_> = words.into_iter().collect();
    assert_eq!(distinct.len(), 80);
}

#[test]
fn free_letters_include_unused_non_scalar_code_points() {
    let word: Vec<_> = (0..=crate::regular_language::MAX_STRING_CODE_POINT)
        .filter(|&point| point != 0xd800)
        .filter_map(CodePoint::new)
        .collect();
    let mut lowered = lowered_text("(declare-const x String)(assert true)(check-sat)").unwrap();
    lowered.assertions.push(Form::Str(word));
    assert_eq!(
        fresh_letters(&lowered),
        vec![CodePoint::new(0xd800).unwrap()]
    );
}
