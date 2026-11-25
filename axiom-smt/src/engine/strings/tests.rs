//! Named, by-hand membership decisions with the expected result written out.

use crate::check_control::CheckControl;
use crate::engine::nfa::{NfaBound, NfaBudget, NfaOperation};
use crate::engine::strings::{
    decide, Builder, Constraint, ConstraintKind, CoreQuality, RegExpr, Verdict,
};
use crate::query::{CancellationToken, CheckLimits};
use crate::regular_language::CodePoint;

fn cp(value: u32) -> CodePoint {
    CodePoint::new(value).expect("an in-alphabet code point")
}

fn word(xs: &[u32]) -> Vec<CodePoint> {
    xs.iter().map(|x| cp(*x)).collect()
}

fn tore(xs: &[u32]) -> RegExpr {
    RegExpr::ToRe { word: word(xs) }
}

fn range(lo: u32, hi: u32) -> RegExpr {
    RegExpr::Range {
        lo: cp(lo),
        hi: cp(hi),
    }
}

fn in_at(index: u32, expr: RegExpr) -> Constraint {
    Constraint {
        index,
        kind: ConstraintKind::In {
            expr: Box::new(expr),
        },
    }
}

fn notin_at(index: u32, expr: RegExpr) -> Constraint {
    Constraint {
        index,
        kind: ConstraintKind::NotIn {
            expr: Box::new(expr),
        },
    }
}

fn eq_at(index: u32, w: &[u32]) -> Constraint {
    Constraint {
        index,
        kind: ConstraintKind::Equal { word: word(w) },
    }
}

fn neq_at(index: u32, w: &[u32]) -> Constraint {
    Constraint {
        index,
        kind: ConstraintKind::NotEqual { word: word(w) },
    }
}

fn live() -> CheckControl {
    CheckControl::new(&CheckLimits::default())
}

fn stopped() -> CheckControl {
    let token = CancellationToken::new();
    let control = CheckControl::new(&CheckLimits {
        cancellation: Some(token.clone()),
        ..CheckLimits::default()
    });
    token.cancel();
    control
}

fn budget() -> NfaBudget {
    NfaBudget::new(4_000_000, 16_000_000, 4_000_000_000)
}

/// Runs the decision, panicking on the internal error (a re-check failure),
/// which none of these by-hand decisions should raise.
fn verdict(constraints: &[Constraint], budget: NfaBudget, control: &CheckControl) -> Verdict {
    decide(constraints, budget, control).expect("the by-hand decision raises no internal error")
}

fn witness_cps(verdict: Verdict) -> Vec<u32> {
    match verdict {
        Verdict::Witness(witness) => witness.iter().map(|c| c.as_u32()).collect(),
        other => panic!("expected a witness, got {other:?}"),
    }
}

fn assert_witness(verdict: Verdict, expected: &[u32]) {
    assert_eq!(
        witness_cps(verdict),
        expected,
        "the witness is not the expected word"
    );
}

fn assert_empty(verdict: Verdict, expected_core: &[u32], quality: CoreQuality) {
    match verdict {
        Verdict::Empty { core, quality: got } => {
            let mut got_core = core;
            got_core.sort();
            let mut want_core = expected_core.to_vec();
            want_core.sort();
            assert_eq!(got_core, want_core, "the core is not the expected set");
            assert_eq!(got, quality, "the core quality is not as expected");
        }
        other => panic!("expected an empty core, got {other:?}"),
    }
}

#[test]
fn pinned_word_satisfying_a_positive_membership_is_witness() {
    let constraints = [in_at(0, tore(&[97, 98])), eq_at(1, &[97, 98])];
    assert_witness(verdict(&constraints, budget(), &live()), &[97, 98]);
}

#[test]
fn pinned_word_outside_a_positive_membership_is_empty() {
    let constraints = [in_at(0, tore(&[97, 98])), eq_at(1, &[97, 99])];
    assert_empty(
        verdict(&constraints, budget(), &live()),
        &[0, 1],
        CoreQuality::Reduced,
    );
}

#[test]
fn pinned_word_satisfying_a_negative_membership_is_witness() {
    let constraints = [notin_at(0, tore(&[97, 98])), eq_at(1, &[97, 99])];
    assert_witness(verdict(&constraints, budget(), &live()), &[97, 99]);
}

#[test]
fn pinned_word_inside_a_negative_membership_is_empty() {
    let constraints = [notin_at(0, tore(&[97, 98])), eq_at(1, &[97, 98])];
    assert_empty(
        verdict(&constraints, budget(), &live()),
        &[0, 1],
        CoreQuality::Reduced,
    );
}

#[test]
fn pinned_word_satisfying_a_negative_equality_is_witness() {
    let constraints = [neq_at(0, &[97, 98]), eq_at(1, &[97, 99])];
    assert_witness(verdict(&constraints, budget(), &live()), &[97, 99]);
}

#[test]
fn pinned_word_equal_to_a_negative_equality_is_empty() {
    let constraints = [neq_at(0, &[97, 98]), eq_at(1, &[97, 98])];
    assert_empty(
        verdict(&constraints, budget(), &live()),
        &[0, 1],
        CoreQuality::Reduced,
    );
}

#[test]
fn conflicting_positive_equalities_are_empty() {
    let constraints = [eq_at(0, &[97, 98]), eq_at(1, &[97, 99])];
    assert_empty(
        verdict(&constraints, budget(), &live()),
        &[0, 1],
        CoreQuality::Reduced,
    );
}

#[test]
fn two_memberships_with_one_word_intersection_witness_is_that_word() {
    let left = RegExpr::Union {
        e0: Box::new(tore(&[97, 98])),
        e1: Box::new(tore(&[99, 100])),
    };
    let right = RegExpr::Union {
        e0: Box::new(tore(&[97, 98])),
        e1: Box::new(tore(&[101, 102])),
    };
    let constraints = [in_at(0, left), in_at(1, right)];
    assert_witness(verdict(&constraints, budget(), &live()), &[97, 98]);
}

#[test]
fn positive_and_negative_of_the_same_language_is_empty_core_of_two() {
    let constraints = [in_at(0, tore(&[97, 98])), notin_at(1, tore(&[97, 98]))];
    assert_empty(
        verdict(&constraints, budget(), &live()),
        &[0, 1],
        CoreQuality::Reduced,
    );
}

#[test]
fn complement_of_re_all_is_empty_core_of_one() {
    let constraints = [in_at(0, RegExpr::Comp(Box::new(RegExpr::All)))];
    assert_empty(
        verdict(&constraints, budget(), &live()),
        &[0],
        CoreQuality::Reduced,
    );
}

#[test]
fn negative_equality_removing_the_only_word_is_empty() {
    let constraints = [in_at(0, tore(&[97, 98])), neq_at(1, &[97, 98])];
    assert_empty(
        verdict(&constraints, budget(), &live()),
        &[0, 1],
        CoreQuality::Reduced,
    );
}

#[test]
fn loop_with_bound_680_within_a_stated_budget() {
    let base = RegExpr::Union {
        e0: Box::new(tore(&[97])),
        e1: Box::new(tore(&[98])),
    };
    let expr = RegExpr::Loop {
        lower: 1,
        upper: 680,
        base: Box::new(base),
    };
    let constraints = [in_at(0, expr)];
    let witness = witness_cps(verdict(&constraints, budget(), &live()));
    assert!(
        witness == [97] || witness == [98],
        "the shortest loop word is one symbol over the alphabet, got {witness:?}"
    );
}

#[test]
fn expression_past_the_budget_is_incomplete_naming_the_operation() {
    let expr = RegExpr::Comp(Box::new(RegExpr::AllChar));
    let constraints = [in_at(0, expr)];
    let tiny = NfaBudget::new(1, 1, 1_000_000);
    assert_eq!(
        verdict(&constraints, tiny, &live()),
        Verdict::Incomplete {
            operation: NfaOperation::Complement,
            bound: NfaBound::States,
        }
    );
}

#[test]
fn a_stopped_control_is_stopped_never_a_budget() {
    let constraints = [in_at(0, tore(&[97]))];
    assert_eq!(
        verdict(&constraints, budget(), &stopped()),
        Verdict::Stopped
    );
}

#[test]
fn the_same_expression_twice_is_built_once() {
    let expr = RegExpr::Star(Box::new(RegExpr::Union {
        e0: Box::new(tore(&[97])),
        e1: Box::new(tore(&[98])),
    }));
    let mut builder = Builder::new(budget());
    builder
        .build(&expr, &live())
        .expect("the first build succeeds");
    builder
        .build(&expr, &live())
        .expect("the second build is a cache hit");
    assert_eq!(builder.builds(), 1, "a repeated expression must build once");
}

#[test]
fn star_of_single_symbol_witness_is_the_empty_word() {
    let expr = RegExpr::Star(Box::new(tore(&[97])));
    let constraints = [in_at(0, expr)];
    assert_witness(verdict(&constraints, budget(), &live()), &[]);
}

#[test]
fn range_with_reversed_bounds_is_empty() {
    let constraints = [in_at(0, range(99, 97))];
    assert_empty(
        verdict(&constraints, budget(), &live()),
        &[0],
        CoreQuality::Reduced,
    );
}

#[test]
fn allchar_membership_witness_is_the_lowest_code_point() {
    let constraints = [in_at(0, RegExpr::AllChar)];
    assert_witness(verdict(&constraints, budget(), &live()), &[0]);
}

#[test]
fn power_of_zero_is_the_empty_word() {
    let expr = RegExpr::Pow {
        exponent: 0,
        base: Box::new(tore(&[97])),
    };
    let constraints = [in_at(0, expr)];
    assert_witness(verdict(&constraints, budget(), &live()), &[]);
}

#[test]
fn no_constraints_is_the_empty_word_witness() {
    let constraints: Vec<Constraint> = Vec::new();
    assert_witness(verdict(&constraints, budget(), &live()), &[]);
}

#[test]
fn intersection_of_disjoint_words_is_empty() {
    let expr = RegExpr::Inter {
        e0: Box::new(tore(&[97])),
        e1: Box::new(tore(&[98])),
    };
    let constraints = [in_at(0, expr)];
    assert_empty(
        verdict(&constraints, budget(), &live()),
        &[0],
        CoreQuality::Reduced,
    );
}

#[test]
fn difference_removes_a_word_leaving_the_other() {
    let expr = RegExpr::Diff {
        e0: Box::new(RegExpr::Union {
            e0: Box::new(tore(&[97])),
            e1: Box::new(tore(&[98])),
        }),
        e1: Box::new(tore(&[97])),
    };
    let constraints = [in_at(0, expr)];
    assert_witness(verdict(&constraints, budget(), &live()), &[98]);
}

#[test]
fn a_single_positive_equality_is_its_own_witness() {
    let constraints = [eq_at(0, &[0, 0xD7FF, 0x10000])];
    assert_witness(
        verdict(&constraints, budget(), &live()),
        &[0, 0xD7FF, 0x10000],
    );
}

// A named guard: the Stopped arm must not be mistaken for a budget refusal.
#[test]
fn a_stopped_control_reports_stopped_not_incomplete() {
    let constraints = [in_at(0, RegExpr::AllChar)];
    match verdict(&constraints, NfaBudget::new(0, 0, 0), &stopped()) {
        Verdict::Stopped => {}
        other => panic!("expected Stopped, got {other:?}"),
    }
}

/// One file read from SMT-LIB text: the pinned word is checked against the
/// membership, not accepted on the equality alone.
#[test]
fn a_read_file_checks_the_pinned_word_against_a_membership() {
    // The pinned word does not belong to the membership's language: the
    // file is unsat, and the core names both asserts.
    let text = "(declare-fun x () String)\n(assert (= x \"a\"))\n(assert (str.in_re x (str.to_re \"b\")))\n";
    let model = super::replay_reader::read_text(text).expect("the file reads");
    let (d, _) = super::replay::decide_file(&model, super::replay::budget_of(1_000));
    assert_eq!(d.verdict, "unsat");
    assert_eq!(d.core, vec![0, 1]);

    // The negated membership holds of the pinned word: the file is sat.
    let text = "(declare-fun x () String)\n(assert (= x \"a\"))\n(assert (not (str.in_re x (str.to_re \"b\"))))\n";
    let model = super::replay_reader::read_text(text).expect("the file reads");
    let (d, _) = super::replay::decide_file(&model, super::replay::budget_of(1_000));
    assert_eq!(d.verdict, "sat");

    // A positive membership that holds of the pinned word is sat.
    let text = "(declare-fun x () String)\n(assert (= x \"a\"))\n(assert (str.in_re x (str.to_re \"a\")))\n";
    let model = super::replay_reader::read_text(text).expect("the file reads");
    let (d, _) = super::replay::decide_file(&model, super::replay::budget_of(1_000));
    assert_eq!(d.verdict, "sat");
}

/// A negated equality is not a pin: the pin word would falsify it.
#[test]
fn a_negated_equality_is_not_a_pin() {
    // The variable is only constrained to differ from the constant: sat.
    let text = "(declare-fun x () String)\n(assert (not (= x \"a\")))\n";
    let model = super::replay_reader::read_text(text).expect("the file reads");
    let (d, _) = super::replay::decide_file(&model, super::replay::budget_of(1_000));
    assert_eq!(d.verdict, "sat");
    assert_ne!(d.witnesses, vec![(0, word(&[97]))]);

    // The positive equality pins the variable to the constant.
    let text = "(declare-fun x () String)\n(assert (= x \"a\"))\n";
    let model = super::replay_reader::read_text(text).expect("the file reads");
    let (d, _) = super::replay::decide_file(&model, super::replay::budget_of(1_000));
    assert_eq!(d.verdict, "sat");
    assert_eq!(d.witnesses, vec![(0, word(&[97]))]);
}

/// A Boolean defined exactly once is eliminated with its definition assert
/// dropped; the remaining constraint alone decides the file.
#[test]
fn a_defined_boolean_is_eliminated_with_its_definition() {
    // T is defined as x = "a"; the assert (not T) leaves x free of the
    // constant: sat. The definition assert must not survive as a
    // constraint.
    let text = "(declare-fun T () Bool)\n(declare-fun x () String)\n(assert (= T (= x \"a\")))\n(assert (not T))\n";
    let model = super::replay_reader::read_text(text).expect("the file reads");
    let (d, _) = super::replay::decide_file(&model, super::replay::budget_of(1_000));
    assert_eq!(d.verdict, "sat");

    // Asserting T instead pins x to the constant and contradicts nothing
    // here, so this is sat with the pin word.
    let text = "(declare-fun T () Bool)\n(declare-fun x () String)\n(assert (= T (= x \"a\")))\n(assert T)\n(assert (not (str.in_re x (str.to_re \"a\"))))\n";
    let model = super::replay_reader::read_text(text).expect("the file reads");
    let (d, _) = super::replay::decide_file(&model, super::replay::budget_of(1_000));
    assert_eq!(d.verdict, "unsat");
}

/// The concatenation and union operators are n-ary: every argument is read,
/// folded left to right.
#[test]
fn a_concatenation_reads_all_of_its_arguments() {
    // "a" ++ re.all is the set of words starting with "a"; the pinned
    // word "ab" belongs to it, so the negated membership is unsat. A
    // reader that stopped at the second argument would see only {"a"}
    // and answer sat.
    let text = "(declare-fun x () String)\n(assert (= x \"ab\"))\n(assert (not (str.in_re x (re.++ (str.to_re \"a\") re.all))))\n";
    let model = super::replay_reader::read_text(text).expect("the file reads");
    let (d, _) = super::replay::decide_file(&model, super::replay::budget_of(1_000));
    assert_eq!(d.verdict, "unsat");

    // A three-argument union: the witness is one of the three letters.
    let text = "(declare-fun x () String)\n(assert (str.in_re x (re.union (str.to_re \"a\") (str.to_re \"b\") (str.to_re \"c\"))))\n";
    let model = super::replay_reader::read_text(text).expect("the file reads");
    let (d, _) = super::replay::decide_file(&model, super::replay::budget_of(1_000));
    assert_eq!(d.verdict, "sat");
    let (_, w) = &d.witnesses[0];
    let cps: Vec<u32> = w.iter().map(|cp| cp.as_u32()).collect();
    assert_eq!(cps.len(), 1, "the witness is one letter: {cps:?}");
    assert!(
        (97..=99).contains(&cps[0]),
        "the witness is a, b or c: {cps:?}"
    );
}

/// Let bindings are substituted before the decision: a bound regular
/// expression is read, and `str.to_re` accepts a word built by `str.++`.
#[test]
fn a_let_binds_a_regex_and_a_string_term_is_a_word() {
    // The let binds the union of the two letters; the membership is the
    // bound expression.
    let text = "(declare-fun x () String)\n(assert (let ((E (re.union (str.to_re \"a\") (str.to_re \"b\")))) (str.in_re x E)))\n";
    let model = super::replay_reader::read_text(text).expect("the file reads");
    let (d, _) = super::replay::decide_file(&model, super::replay::budget_of(1_000));
    assert_eq!(d.verdict, "sat");
    let cps: Vec<u32> = d.witnesses[0].1.iter().map(|cp| cp.as_u32()).collect();
    assert_eq!(cps.len(), 1, "the witness is one letter: {cps:?}");
    assert!(
        (97..=98).contains(&cps[0]),
        "the witness is a or b: {cps:?}"
    );

    // str.to_re of a str.++ is the concatenation: x must be "BC".
    let text =
        "(declare-fun x () String)\n(assert (str.in_re x (str.to_re (str.++ \"B\" \"C\"))))\n";
    let model = super::replay_reader::read_text(text).expect("the file reads");
    let (d, _) = super::replay::decide_file(&model, super::replay::budget_of(1_000));
    assert_eq!(d.verdict, "sat");
    assert_eq!(d.witnesses, vec![(0, word(&[66, 67]))]);

    // The same word pinned by an equality contradicts the negated
    // membership: unsat.
    let text = "(declare-fun x () String)\n(assert (= x \"BC\"))\n(assert (not (str.in_re x (str.to_re (str.++ \"B\" \"C\")))))\n";
    let model = super::replay_reader::read_text(text).expect("the file reads");
    let (d, _) = super::replay::decide_file(&model, super::replay::budget_of(1_000));
    assert_eq!(d.verdict, "unsat");
}
