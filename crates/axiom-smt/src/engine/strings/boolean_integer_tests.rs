//! The integer-conflict check: each rule's acceptance with its satisfiable
//! control, and proofs altered after the search.

use super::super::extended_skeleton;
use super::*;
use crate::engine::strings::stab_reader::lowered_text;
use crate::query::CheckLimits;

fn live() -> CheckControl {
    CheckControl::new(&CheckLimits::default())
}

const DECLARED: &str = "(declare-const b Bool)(declare-const x String)(declare-const y String)\
                        (declare-const n Int)(declare-const m Int)";

/// The lowered script, its extended skeleton and its assertions' root
/// literals; every assertion is one atom or a negated one.
fn roots(assertions: &str) -> (Lowered, Skeleton, Vec<Lit>) {
    // The disjunction with `b` keeps every script on the extended skeleton.
    let text = format!("{DECLARED}(assert (or b (> (str.len x) n))){assertions}(check-sat)");
    let lowered = lowered_text(&text).unwrap();
    let skeleton = extended_skeleton(&lowered).unwrap();
    let roots = skeleton.evidence.roots[1..].to_vec();
    (lowered, skeleton, roots)
}

/// Whether the clause negating every root after the first is justified.
fn refuted(assertions: &str) -> bool {
    let (lowered, skeleton, roots) = roots(assertions);
    let clause: Vec<Lit> = roots.iter().map(|&l| !l).collect();
    justified(&lowered, &skeleton, &[clause], &live())
}

fn support_of(assertions: &str) -> Support {
    let (lowered, skeleton, roots) = roots(assertions);
    support(&lowered, &skeleton, &atoms_of(&skeleton), &roots, &live())
}

/// A searched proof of the facts of `assertions`, with those facts.
fn proved(assertions: &str) -> (Proof, Support) {
    let support = support_of(assertions);
    let cases: Vec<&String> = support.lengths.keys().collect();
    let mut nodes = NODES;
    let proof = search(
        &support.facts,
        &support.lengths,
        &cases,
        0,
        &mut nodes,
        &live(),
    )
    .expect("a proof");
    (proof, support)
}

fn accepted(proof: &Proof, support: &Support) -> bool {
    check(proof, &support.facts, &support.lengths, 0, &live())
}

#[test]
fn length_projection_keeps_multiplicity_and_constants() {
    assert!(refuted(
        "(assert (= x (str.++ y y \"a\")))(assert (= (str.len x) (* 2 (str.len y))))"
    ));
    // Satisfiable: x = y ++ y ++ "a" has length 2|y| + 1.
    assert!(!refuted(
        "(assert (= x (str.++ y y \"a\")))(assert (= (str.len x) (+ 1 (* 2 (str.len y)))))"
    ));
    // A disequation states no length.
    assert!(!refuted(
        "(assert (not (= x (str.++ y \"a\"))))(assert (= (str.len x) (str.len y)))"
    ));
}

#[test]
fn every_length_is_nonnegative() {
    assert!(refuted("(assert (< (str.len x) 0))"));
    assert!(!refuted("(assert (<= (str.len x) 0))"));
}

#[test]
fn membership_lengths_follow_the_residual_recurrence() {
    assert!(refuted(
        "(assert (str.in_re x (re.* (str.to_re \"ab\"))))(assert (= (str.len x) 3))"
    ));
    assert!(refuted(
        "(assert (str.in_re x (re.+ (re.union (str.to_re \"}d\") (str.to_re \"^'r'\")))))\
         (assert (= 3 (str.len x)))"
    ));
    assert!(!refuted(
        "(assert (str.in_re x (re.* (str.to_re \"ab\"))))(assert (= (str.len x) 4))"
    ));
}

#[test]
fn a_long_singleton_recurrence_keeps_its_exact_length() {
    let expression = RegExpr::Pow {
        exponent: 4_097,
        base: Box::new(RegExpr::ToRe {
            word: vec![crate::regular_language::CodePoint::new(u32::from('a')).unwrap()],
        }),
    };
    assert_eq!(
        possible_lengths(&[(expression, true)], &live()),
        Some(vec![Lengths {
            start: 4_097,
            period: None,
        }])
    );
}

#[test]
fn a_length_recurrence_stops_with_its_control() {
    let stopped = CheckControl::with_test_clock(
        &CheckLimits {
            timeout: Some(std::time::Duration::ZERO),
            ..CheckLimits::default()
        },
        || std::time::Duration::from_millis(1),
    );
    assert!(possible_lengths(&[(RegExpr::All, true)], &stopped).is_none());
}

#[test]
fn a_recurrence_past_its_state_cap_leaves_the_domain_out() {
    // Each letter starts its own run of 2600 letters: one residual per
    // letter at every step, so the seen state sets grow by the letter count.
    let runs = |letters: &str| {
        let words: Vec<String> = letters
            .chars()
            .map(|c| {
                format!("(re.++ (str.to_re \"{c}\") ((_ re.loop 2599 2599) (str.to_re \"{c}\")))")
            })
            .collect();
        format!(
            "(assert (str.in_re x (re.union {})))(assert (= (str.len x) 5))",
            words.join(" ")
        )
    };
    assert!(refuted(&runs("abc")));
    assert!(!refuted(&runs("abcdefghijklmnopqrstuvwxyz")));
}

#[test]
fn elimination_stops_with_its_control() {
    let support = support_of("(assert (> n 2))(assert (< n 1))");
    assert!(eliminate(&support.facts, &live()).is_some());
    let stopped = CheckControl::with_test_clock(
        &CheckLimits {
            timeout: Some(std::time::Duration::ZERO),
            ..CheckLimits::default()
        },
        || std::time::Duration::from_millis(1),
    );
    assert!(eliminate(&support.facts, &stopped).is_none());
}

#[test]
fn a_large_elimination_proves_only_the_conflicting_bounds() {
    let variable = Linear::unknown(Unknown::Int("n".into()));
    let mut facts = vec![Fact::new(variable.clone(), Relation::AtMost); 4_001];
    facts.push(Fact::new(
        variable.scaled(&ExactInteger::from(-1)).shifted(1),
        Relation::AtMost,
    ));
    let steps = eliminate(&facts, &live()).expect("conflicting bounds");
    assert!(check(
        &Proof::Leaf(steps),
        &facts,
        &BTreeMap::new(),
        0,
        &live(),
    ));

    facts.last_mut().unwrap().linear.constant = zero();
    assert!(eliminate(&facts, &live()).is_none());
}

#[test]
fn a_negative_membership_complements_words_not_lengths() {
    // Every word of length one but "a" is outside {"a"}.
    assert!(!refuted(
        "(assert (not (str.in_re x (str.to_re \"a\"))))(assert (= (str.len x) 1))"
    ));
    assert!(refuted(
        "(assert (not (str.in_re x (re.* re.allchar))))(assert (= (str.len x) 1))"
    ));
}

#[test]
fn the_alphabet_reaches_the_largest_code_point() {
    // A letter above \u{ffff} still has length one.
    assert!(!refuted(
        "(assert (str.in_re x re.allchar))\
         (assert (not (str.in_re x (re.range \"\\u{0}\" \"\\u{ffff}\"))))\
         (assert (= (str.len x) 1))"
    ));
}

#[test]
fn length_cases_cover_every_possible_length() {
    // Lengths 1, and 3 + 2k for every k >= 0.
    let both = "(assert (str.in_re x (re.union (str.to_re \"a\") \
                (re.++ (str.to_re \"aaa\") (re.* (str.to_re \"bb\"))))))";
    assert!(refuted(&format!("{both}(assert (= (str.len x) 2))")));
    assert!(refuted(&format!("{both}(assert (= (str.len x) 6))")));
    assert!(!refuted(&format!("{both}(assert (= (str.len x) 7))")));
    let (proof, support) = proved(&format!("{both}(assert (= (str.len x) 2))"));
    let Proof::Cases { variable, children } = proof else {
        panic!("cases expected");
    };
    // One possible length left unrefuted is no proof.
    let fewer = Proof::Cases {
        variable,
        children: children[..1].to_vec(),
    };
    assert!(!accepted(&fewer, &support));
}

#[test]
fn comparisons_normalize_with_their_polarity_and_offsets() {
    assert!(refuted("(assert (< n 0))(assert (>= n 0))"));
    assert!(!refuted("(assert (not (< n 0)))(assert (= n 0))"));
    assert!(refuted("(assert (not (<= n m)))(assert (<= n m))"));
    assert!(!refuted("(assert (not (<= n m)))(assert (> n m))"));
}

#[test]
fn rounding_refutes_what_no_integer_meets() {
    assert!(refuted("(assert (= (* 2 n) 1))"));
    assert!(refuted("(assert (<= (* 2 n) 1))(assert (>= (* 2 n) 1))"));
    assert!(!refuted("(assert (<= (* 2 n) 2))(assert (>= (* 2 n) 2))"));
    assert!(!refuted("(assert (<= (* 2 n) (- 1)))(assert (>= n (- 1)))"));
}

#[test]
fn a_disequality_splits_into_both_sides() {
    assert!(refuted(
        "(assert (not (= n 0)))(assert (>= n 0))(assert (<= n 0))"
    ));
    assert!(!refuted(
        "(assert (not (= n 0)))(assert (>= n 0))(assert (<= n 1))"
    ));
    let (proof, support) = proved("(assert (not (= n 0)))(assert (>= n 0))(assert (<= n 0))");
    let Proof::Unequal { fact, below, above } = proof else {
        panic!("a split expected");
    };
    // A side refuted with the other side's bound is no proof.
    let borrowed = Proof::Unequal {
        fact,
        below: above.clone(),
        above: below.clone(),
    };
    assert!(!accepted(&borrowed, &support));
    assert!(accepted(&Proof::Unequal { fact, below, above }, &support));
}

#[test]
fn a_split_refutes_both_children_in_their_own_facts() {
    let support = support_of("(assert (>= n 0))(assert (<= n 0))(assert (not (= n 0)))");
    let n = Linear::unknown(Unknown::Int("n".into()));
    // n <= 0 or n >= 1: each child closes only with its own bound.
    let leaf = |facts: &[Fact]| Proof::Leaf(eliminate(facts, &live()).expect("a conflict"));
    let below_facts = [
        support.facts.clone(),
        vec![Fact::new(n.clone(), Relation::AtMost)],
    ]
    .concat();
    let above_facts = [
        support.facts.clone(),
        vec![Fact::new(
            n.scaled(&ExactInteger::from(-1)).shifted(1),
            Relation::AtMost,
        )],
    ]
    .concat();
    let below = eliminate(&below_facts, &live());
    let above = leaf(&above_facts);
    // The below side is satisfiable at n = 0, so it has no conflict.
    assert!(below.is_none());
    let gap = Proof::Split {
        at: n.clone(),
        below: Box::new(above.clone()),
        above: Box::new(above),
    };
    assert!(!accepted(&gap, &support));
}

#[test]
fn a_farkas_leaf_needs_its_exact_multipliers() {
    let (proof, support) = proved("(assert (<= n 0))(assert (>= n 1))");
    let Proof::Leaf(steps) = &proof else {
        panic!("a leaf expected");
    };
    assert!(accepted(&proof, &support));
    let mut flipped = steps.clone();
    let last = flipped.last_mut().unwrap();
    last.parts[0].1 = last.parts[0].1.neg();
    assert!(!accepted(&Proof::Leaf(flipped), &support));
    let mut moved = steps.clone();
    let last = moved.last_mut().unwrap();
    last.parts[0].0 = support.facts.len() + 7;
    assert!(!accepted(&Proof::Leaf(moved), &support));
    assert!(!refuted("(assert (<= n 0))(assert (>= n 0))"));
    // Two equations conflict whichever way their difference falls.
    assert!(refuted("(assert (= n 4))(assert (= n 3))"));
    assert!(refuted("(assert (= n 3))(assert (= n 4))"));
}

#[test]
fn the_clause_is_justified_only_with_its_whole_support() {
    let assertions = "(assert (= x (str.++ y \"a\")))(assert (= (str.len x) (str.len y)))";
    assert!(refuted(assertions));
    let (lowered, skeleton, roots) = roots(assertions);
    for kept in &roots {
        let clause = vec![!*kept];
        assert!(!justified(&lowered, &skeleton, &[clause], &live()));
    }
}

#[test]
fn a_literal_that_is_no_atom_states_nothing() {
    let (lowered, skeleton, _) = roots("(assert (< n 0))");
    let clause = vec![Lit(0)];
    assert!(!justified(&lowered, &skeleton, &[clause], &live()));
}

#[test]
fn a_variable_equal_to_a_literal_is_its_singleton_membership() {
    let pairs = "(assert (str.in_re x (re.* (str.to_re \"aa\"))))(assert (= (str.len x) 2))";
    assert!(refuted(&format!("{pairs}(assert (not (= x \"aa\")))")));
    assert!(refuted(&format!("{pairs}(assert (not (= \"aa\" x)))")));
    let letters = "(assert (str.in_re x (re.* (re.union (str.to_re \"a\") (str.to_re \"b\")))))\
                   (assert (= (str.len x) 2))";
    assert!(!refuted(&format!("{letters}(assert (not (= x \"aa\")))")));
    assert!(refuted("(assert (= x \"abc\"))(assert (= (str.len x) 2))"));
}

#[test]
fn constant_disequalities_use_the_checked_split_rule() {
    let facts = vec![Fact::new(Linear::constant(0.into()), Relation::NonZero)];
    let mut nodes = NODES;
    let proof = search(&facts, &BTreeMap::new(), &[], 0, &mut nodes, &live()).unwrap();
    assert!(check(&proof, &facts, &BTreeMap::new(), 0, &live()));
    let changed = vec![Fact::new(Linear::constant(1.into()), Relation::NonZero)];
    assert!(!check(&proof, &changed, &BTreeMap::new(), 0, &live()));
    assert!(search(&changed, &BTreeMap::new(), &[], 0, &mut nodes, &live()).is_none());
}

#[test]
fn checked_character_counts_follow_equations_and_positive_memberships() {
    let source = r#"(assert (= x (str.++ y "a")))(assert (= x (str.++ "b" z)))
        (assert (str.in_re y (re.* (str.to_re "a"))))
        (assert (str.in_re z (re.* (str.to_re "a"))))"#;
    let make = |assertions: &str| {
        let text = format!(
            "(declare-const x String)(declare-const y String)(declare-const z String){assertions}"
        );
        let lowered = lowered_text(&text).unwrap();
        let skeleton = extended_skeleton(&lowered).unwrap();
        let clause: Vec<_> = skeleton
            .evidence
            .roots
            .iter()
            .map(|&literal| !literal)
            .collect();
        parikh_justified(&lowered, &skeleton, &clause, &live())
    };
    assert!(make(source));
    assert!(!make(
        &source.replace("(assert (str.in_re y (re.* (str.to_re \"a\"))))", "")
    ));
    assert!(!make(&source.replace(
        "(assert (str.in_re y (re.* (str.to_re \"a\"))))",
        "(assert (not (str.in_re y (re.* (str.to_re \"a\")))))",
    )));
    assert!(make(
        r#"(assert (= x (str.++ y "\u{3bb}")))(assert (= x (str.++ "\u{1f600}" z)))
        (assert (str.in_re y (re.* (str.to_re "\u{3bb}"))))
        (assert (str.in_re z (re.* (str.to_re "\u{3bb}"))))"#
    ));
}
