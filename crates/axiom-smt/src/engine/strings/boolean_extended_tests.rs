//! The extended skeleton: integer atoms, purified extended terms and their
//! reductions, the lengths step, and checked initial refutations.

use super::*;
use crate::engine::strings::stab_reader::lowered_text;
use crate::query::CheckLimits;

fn live() -> Rc<CheckControl> {
    Rc::new(CheckControl::new(&CheckLimits::default()))
}

fn answer(script: &str) -> ScriptAnswer {
    let lowered = lowered_text(script).unwrap();
    super::super::driver::decide_lowered(&lowered, &live()).unwrap()
}

const BXN: &str = "(declare-const b Bool)(declare-const x String)(declare-const y String)\
                   (declare-const n Int)";

fn script(assertions: &str) -> String {
    format!("{BXN}{assertions}(check-sat)")
}

fn extended(assertions: &str) -> Result<Skeleton, String> {
    extended_skeleton(&lowered_text(&script(assertions)).unwrap())
}

#[test]
fn zero_lengths_pin_words_before_membership_refutations() {
    for assertions in [
        "(assert (str.in_re x (re.* (re.range \"a\" \"u\"))))\
         (assert (<= (str.len x) 0))\
         (assert (not (str.in_re (str.++ x \"z\" x \"a\")\
                     (re.++ (re.* (str.to_re \"z\")) (str.to_re \"a\")))))",
        "(assert (str.in_re x (re.* (re.range \"a\" \"u\"))))\
         (assert (>= 0 (str.len x)))\
         (assert (not (str.in_re (str.++ \"b\" x \"z\" \"a\" x)\
                     (re.++ (str.to_re \"bz\") (str.to_re \"a\")))))",
    ] {
        assert_eq!(
            answer(&script(assertions)),
            ScriptAnswer::Unsat,
            "{assertions}"
        );
    }
}

#[test]
fn conditional_and_negated_zero_lengths_do_not_pin_nonempty_words() {
    for assertions in [
        "(assert (= x \"a\"))(assert (or b (<= (str.len x) 0)))",
        "(assert (= x \"a\"))(assert (not (= (str.len x) 0)))",
        "(assert (= x \"\\u{1f600}\"))(assert (<= (str.len x) 1))",
        "(assert (= x \"a\"))(assert (not (str.in_re (str.++ x \"z\" x \"a\")\
               (re.++ (re.* (str.to_re \"z\")) (str.to_re \"a\")))))",
    ] {
        assert_eq!(
            answer(&script(assertions)),
            ScriptAnswer::Sat,
            "{assertions}"
        );
    }
}

#[test]
fn only_the_extended_skeleton_takes_integer_atoms_and_extended_terms() {
    let assertions = "(assert (or b (> (str.len x) n)))\
                      (assert (= (str.substr x 1 2) (str.at y 0)))\
                      (assert (= (str.indexof x \"=\" 0) (ite b 1 2)))\
                      (assert (= y (str.replace x \"a\" \"b\")))\
                      (assert (str.contains x \"c\"))\
                      (assert (not (str.prefixof \"p\" y)))\
                      (assert (str.suffixof \"s\" x))";
    let lowered = lowered_text(&script(assertions)).unwrap();
    assert!(skeleton(&lowered).is_err());
    let extended = extended_skeleton(&lowered).unwrap();
    assert!(extended.extended);
    assert!(extended.atoms.iter().any(|atom| atom.integer));
    // One lazy reduction each for the indexof and the replace.
    assert_eq!(extended.lazy.len(), 2);
    assert!(!extended.lemmas.is_empty());
}

#[test]
fn a_repeated_term_is_purified_once() {
    let once = extended("(assert (= (str.at x 0) \"a\"))").unwrap();
    let twice =
        extended("(assert (= (str.at x 0) \"a\"))(assert (or b (= (str.at x 0) y)))").unwrap();
    assert_eq!(once.fresh_strings.len(), twice.fresh_strings.len());
}

#[test]
fn the_extended_skeleton_refuses_what_it_does_not_reduce() {
    for (assertion, reason) in [
        ("(assert (> (* n n) 1))", "a nonlinear integer term"),
        (
            "(assert (= n (str.to_code x)))",
            "an integer term the Boolean layer does not read: str.to_code",
        ),
    ] {
        let refused = extended(assertion).unwrap_err();
        assert_eq!(refused, reason, "{assertion}");
    }
    // A product with one constant factor is linear.
    assert!(extended("(assert (> (* 2 n) (str.len x)))").is_ok());
    assert!(extended("(assert (= n (str.indexof x y 0)))").is_ok());
}

#[test]
fn boolean_structure_over_lengths_and_extended_terms_is_decided_sat() {
    for assertions in [
        "(assert (or (= x \"ab\") (= x \"abc\")))(assert (> (str.len x) 2))",
        "(assert (= n (str.len x)))(assert (or b (= n 4)))(assert (not b))\
         (assert (= (str.substr x 1 2) \"bc\"))(assert (= (str.at x 0) \"a\"))",
        "(assert (= (str.indexof x \"=\" 0) 2))(assert (or b (str.contains x \"q\")))",
        "(assert (= (str.indexof x \"a\" 1) 3))(assert (str.prefixof \"a\" x))",
        "(assert (= (str.replace x \"a\" \"bb\") y))(assert (str.contains x \"a\"))\
         (assert (or b (= (str.len y) 4)))(assert (not b))",
        "(assert (not (str.contains x \"a\")))(assert (or (= (str.len x) 2) b))(assert (not b))",
        "(assert (= (ite (str.contains x \"G\") 1 0) 1))(assert (> (str.len x) 3))",
        "(assert (not (str.suffixof \"z\" x)))(assert (str.in_re (str.++ x y) (re.+ (str.to_re \"z\"))))",
        "(assert (= (str.len (ite b x y)) 3))(assert (= (str.len x) 1))",
    ] {
        assert_eq!(answer(&script(assertions)), ScriptAnswer::Sat, "{assertions}");
    }
}

#[test]
fn a_refutation_through_checked_alignment_is_unsat() {
    let assertions = "(assert (or (< n 0) (= (str.substr x 0 1) \"a\")))(assert (>= n 0))\
                      (assert (= (str.at x 0) \"b\"))";
    assert_eq!(answer(&script(assertions)), ScriptAnswer::Unsat);
    let satisfiable = assertions.replace("\"b\"", "\"a\"");
    assert_eq!(answer(&script(&satisfiable)), ScriptAnswer::Sat);
}

#[test]
fn a_refutation_through_checked_integer_and_length_conflicts_is_unsat() {
    for (assertions, control) in [
        // An integer conflict alone.
        (
            "(assert (or b (> n 2)))(assert (or (not b) (> n 2)))(assert (< n 1))(assert (= x \"a\"))",
            "(assert (or b (> n 2)))(assert (or (not b) (> n 2)))(assert (< n 4))(assert (= x \"a\"))",
        ),
        // A length conflict: equal lengths on both sides of a longer word.
        (
            "(assert (or b (= x (str.++ y \"a\"))))(assert (not b))\
             (assert (= (str.len x) (str.len y)))",
            "(assert (or b (= x (str.++ y \"a\"))))(assert (not b))\
             (assert (= (str.len x) (+ 1 (str.len y))))",
        ),
    ] {
        assert_eq!(answer(&script(assertions)), ScriptAnswer::Unsat, "{assertions}");
        assert_eq!(answer(&script(control)), ScriptAnswer::Sat, "{control}");
    }
}

#[test]
fn a_refutation_through_admitted_lazy_groups_is_unsat() {
    for (assertions, control) in [
        // The first "a" at index 2 needs three letters.
        (
            "(assert (= (str.indexof x \"a\" 0) 2))(assert (= (str.len x) 2))",
            "(assert (= (str.indexof x \"a\" 0) 2))(assert (= (str.len x) 3))",
        ),
        // An "a" at or after index 1 needs two letters.
        (
            "(assert (>= (str.indexof x \"a\" n) 1))(assert (= (str.len x) 1))",
            "(assert (>= (str.indexof x \"a\" n) 1))(assert (= (str.len x) 2))",
        ),
        // Replacing the one "a" by "bb" leaves two letters.
        (
            "(assert (= y (str.replace x \"a\" \"bb\")))(assert (str.in_re x (str.to_re \"a\")))\
             (assert (= (str.len y) 1))",
            "(assert (= y (str.replace x \"a\" \"bb\")))(assert (str.in_re x (str.to_re \"a\")))\
             (assert (= (str.len y) 2))",
        ),
    ] {
        assert_eq!(
            answer(&script(assertions)),
            ScriptAnswer::Unsat,
            "{assertions}"
        );
        assert_eq!(answer(&script(control)), ScriptAnswer::Sat, "{control}");
    }
}

#[test]
fn a_long_singleton_length_conflict_is_checked_unsat() {
    let assertions = "(assert (str.in_re x ((_ re.loop 5000 5000) (str.to_re \"a\"))))\
                      (assert (or b (= (str.len x) 4999)))(assert (not b))";
    assert_eq!(answer(&script(assertions)), ScriptAnswer::Unsat);
}

/// SMT-LIB's `str.substr`, `str.indexof` and `str.replace` on small
/// words, for the boundary tests.
fn substr(s: &str, i: i64, n: i64) -> String {
    let len = s.chars().count() as i64;
    if i < 0 || i >= len || n <= 0 {
        return String::new();
    }
    s.chars().skip(i as usize).take(n as usize).collect()
}

fn indexof(s: &str, t: &str, i: i64) -> i64 {
    let len = s.len() as i64;
    if i < 0 || i > len {
        return -1;
    }
    s[i as usize..].find(t).map_or(-1, |at| at as i64 + i)
}

fn replace(s: &str, t: &str, u: &str) -> String {
    if t.is_empty() {
        return format!("{u}{s}");
    }
    s.replacen(t, u, 1)
}

fn int(value: i64) -> String {
    if value < 0 {
        format!("(- {})", -value)
    } else {
        value.to_string()
    }
}

/// `x` pinned by a membership rather than an equation, so the reduction,
/// not a fold, decides the term: the right value is `sat`, any other is
/// not.
fn exact(s: &str, term: &str, sort: &str, right: &str) {
    let pin = format!("(declare-const r {sort})(assert (str.in_re x (str.to_re \"{s}\")))");
    let holds = format!("{pin}(assert (or b (= r {term})))(assert (not b))(assert (= r {right}))");
    assert_eq!(answer(&script(&holds)), ScriptAnswer::Sat, "{holds}");
    let fails =
        format!("{pin}(assert (or b (= r {term})))(assert (not b))(assert (not (= r {right})))");
    assert!(
        matches!(
            answer(&script(&fails)),
            ScriptAnswer::Unknown(_) | ScriptAnswer::Unsat
        ),
        "{fails}"
    );
}

#[test]
fn the_substring_schema_matches_the_standard_at_its_boundaries() {
    for s in ["", "a", "ab", "aba"] {
        for i in [-1, 0, 1, 2, 3] {
            for n in [-1, 0, 1, 2, 4] {
                let term = format!("(str.substr x {} {})", int(i), int(n));
                exact(s, &term, "String", &format!("\"{}\"", substr(s, i, n)));
            }
            let at = format!("(str.at x {})", int(i));
            exact(s, &at, "String", &format!("\"{}\"", substr(s, i, 1)));
        }
    }
}

#[test]
fn the_index_schema_matches_the_standard_at_its_boundaries() {
    for s in ["", "a", "ab", "aab", "abab", "aaa"] {
        for t in ["", "a", "b", "ab", "ba", "aa"] {
            for i in [-1, 0, 1, 2, 5] {
                let term = format!("(str.indexof x \"{t}\" {})", int(i));
                exact(s, &term, "Int", &int(indexof(s, t, i)));
            }
        }
    }
}

#[test]
fn the_replace_schema_matches_the_standard_at_its_boundaries() {
    for s in ["", "a", "ab", "aab", "abab", "aaa"] {
        for t in ["", "a", "ab", "aa"] {
            for u in ["", "c", "cc"] {
                let term = format!("(str.replace x \"{t}\" \"{u}\")");
                exact(s, &term, "String", &format!("\"{}\"", replace(s, t, u)));
            }
        }
    }
}

#[test]
fn the_predicate_memberships_match_the_standard_at_their_boundaries() {
    for s in ["", "a", "ab", "aba"] {
        for t in ["", "a", "b", "ab", "ba", "aba", "abab"] {
            for (head, truth) in [
                ("str.contains", s.contains(t)),
                ("str.prefixof", s.starts_with(t)),
                ("str.suffixof", s.ends_with(t)),
            ] {
                let term = match head {
                    "str.contains" => format!("({head} x \"{t}\")"),
                    _ => format!("({head} \"{t}\" x)"),
                };
                exact(s, &term, "Bool", if truth { "true" } else { "false" });
            }
        }
    }
}

/// SMT-LIB's `str.to_int` on small words: the digits' value, or `-1`.
fn to_int(s: &str) -> i64 {
    if s.is_empty() || !s.bytes().all(|b| b.is_ascii_digit()) {
        return -1;
    }
    s.parse().unwrap()
}

/// `x` pinned by a membership, so the reduction, not a fold, decides the
/// term: the right value is `sat`. A wrong value is never a model, as the
/// original check vetoes it, and its refutation is withheld.
fn reaches(s: &str, term: &str, sort: &str, right: &str) {
    let pin = format!("(declare-const r {sort})(assert (str.in_re x (str.to_re \"{s}\")))");
    let holds = format!("{pin}(assert (or b (= r {term})))(assert (not b))(assert (= r {right}))");
    assert_eq!(answer(&script(&holds)), ScriptAnswer::Sat, "{holds}");
}

#[test]
fn the_conversion_schemas_reach_the_standard_at_their_boundaries() {
    for s in ["", "7", "a", "07", "4a"] {
        reaches(s, "(str.to_int x)", "Int", &int(to_int(s)));
        let at = int(to_int(&substr(s, 0, 1)));
        reaches(s, "(str.to_int (str.at x 0))", "Int", &at);
    }
    for s in ["", "aa"] {
        let len = s.len() as i64;
        for (scale, offset) in [(1, 0), (1, -2), (37, 0)] {
            let value = scale * len + offset;
            let term = format!("(str.from_int (+ (* {scale} (str.len x)) {}))", int(offset));
            let word = if value < 0 {
                String::new()
            } else {
                value.to_string()
            };
            reaches(s, &term, "String", &format!("\"{word}\""));
        }
    }
}

#[test]
fn ground_conversions_fold_to_their_values() {
    for (assertion, value) in [
        ("(assert (= n (str.to_int \"007\")))", "(= n 7)"),
        ("(assert (= n (str.to_int \"\")))", "(= n (- 1))"),
        ("(assert (= n (str.to_int \"-3\")))", "(= n (- 1))"),
        ("(assert (= x (str.from_int (- 4))))", "(= x \"\")"),
        ("(assert (= x (str.from_int 120)))", "(= x \"120\")"),
    ] {
        let skeleton = extended(assertion).unwrap();
        assert!(skeleton.lazy.is_empty(), "{assertion}");
        let holds = format!("{assertion}(assert {value})");
        assert_eq!(answer(&script(&holds)), ScriptAnswer::Sat, "{holds}");
    }
}

#[test]
fn conversions_reach_models_through_their_reductions() {
    for assertions in [
        "(assert (= (str.to_int (str.at x 0)) 7))(assert (= (str.len x) 2))",
        "(assert (= (str.to_int x) (+ n 1)))(assert (> n 254))(assert (< (str.len x) 4))",
        "(assert (= (str.to_int x) 0))(assert (> (str.len x) 2))",
        "(assert (= (str.to_int x) (- 1)))(assert (str.prefixof \"1\" x))",
        "(assert (= (str.from_int n) x))(assert (str.prefixof \"4\" x))(assert (> n 300))",
        "(assert (= (str.from_int n) x))(assert (< n 0))(assert (or b (= (str.len x) 0)))",
    ] {
        assert_eq!(
            answer(&script(assertions)),
            ScriptAnswer::Sat,
            "{assertions}"
        );
    }
}

/// The declarations of the conversion controls.
const CONVERSIONS: &str = "(declare-const b Bool)(declare-const x String)(declare-const y String)\
                           (declare-const m Int)(declare-const k Int)";

/// The answer within 20 seconds: a control the search cannot finish stops.
fn bounded(assertions: &str) -> ScriptAnswer {
    let lowered = lowered_text(&format!("{CONVERSIONS}{assertions}(check-sat)")).unwrap();
    let limits = CheckLimits {
        timeout: Some(std::time::Duration::from_secs(20)),
        ..CheckLimits::default()
    };
    super::super::driver::decide_lowered(&lowered, &Rc::new(CheckControl::new(&limits))).unwrap()
}

/// Scripts with a conversion that a model satisfies.
const CONVERSION_MODELS: [&str; 25] = [
    "(assert (= (str.to_int x) (- 1)))(assert (= (str.len x) 0))",
    "(assert (= (str.to_int x) 7))(assert (= (str.len x) 3))",
    "(assert (= (str.to_int x) 1234))(assert (= (str.len x) 4))",
    "(assert (= (str.to_int x) 5))(assert (= (str.len x) 5))",
    "(assert (str.in_re x (re.+ (re.range \"0\" \"9\"))))(assert (= (str.len x) 4))(assert (>= (str.to_int x) 1000))",
    "(assert (= (str.from_int m) \"0\"))(assert (<= m 0))",
    "(assert (= (str.to_int (str.++ x y)) 12))(assert (= (str.len x) 1))(assert (= (str.len y) 1))",
    "(assert (= (str.to_int (str.substr x 0 2)) 12))",
    "(assert (or b (= (str.to_int x) 12)))(assert (not b))",
    "(assert (= (str.from_int m) \"10\"))",
    "(assert (or b (= (str.to_int \"\\u{ff15}\") (- 1))))(assert (not b))",
    "(assert (= x \"+5\"))(assert (or b (= (str.to_int x) (- 1))))(assert (not b))",
    "(assert (or b (= (str.to_int \"18446744073709551616\") 18446744073709551616)))(assert (not b))",
    "(assert (= (str.from_int m) (str.from_int k)))(assert (not (= m k)))",
    "(assert (= (str.to_int x) 9))(assert (= (str.len x) 1))",
    "(assert (= (str.to_int x) 0))(assert (= (str.len x) 1))",
    "(assert (= (str.to_int (str.from_int m)) (str.to_int x)))(assert (= (str.len x) 3))(assert (= m 7))",
    "(assert (str.in_re x (str.to_re \"1234\")))(assert (or b (= (str.to_int x) 1234)))(assert (not b))",
    "(assert (str.in_re x (str.to_re \"0005\")))(assert (or b (= (str.to_int x) 5)))(assert (not b))",
    "(assert (str.in_re x (str.to_re \"007\")))(assert (or b (= (str.to_int x) 7)))(assert (not b))",
    "(assert (>= m 0))(assert (<= m 0))(assert (or b (= (str.len (str.from_int m)) 1)))(assert (not b))",
    "(assert (or b (= (str.to_int x) 123)))(assert (not b))(assert (= (str.len x) 3))",
    "(assert (or b (= (str.to_int x) 1)))(assert (not b))(assert (= (str.to_int y) 2))\
     (assert (= (str.len x) 1))(assert (= (str.len y) 1))",
    "(assert (or b (= (str.to_int (str.at x 0)) 9)))(assert (not b))",
    "(assert (or b (= (str.from_int m) \"42\")))(assert (not b))(assert (> m 40))",
];

#[test]
fn a_satisfiable_conversion_is_never_unsat() {
    for assertions in CONVERSION_MODELS {
        let answer = bounded(assertions);
        assert!(
            !matches!(answer, ScriptAnswer::Unsat),
            "{assertions}: {answer:?}"
        );
    }
}

#[test]
fn a_refutation_through_admitted_conversions_is_unsat() {
    for assertions in [
        // An empty word reads as -1.
        "(assert (or b (= (str.to_int x) 5)))(assert (not b))(assert (= (str.len x) 0))",
        // One letter reads as one digit at most.
        "(assert (or b (= (str.to_int (str.at x 0)) 12)))(assert (not b))",
        // A word of digits reads as no negative value.
        "(assert (str.in_re x (re.+ (re.range \"0\" \"9\"))))(assert (or b (= (str.to_int x) (- 2))))\
         (assert (not b))",
        // A negative value is written as the empty word.
        "(assert (< m 0))(assert (or b (= (str.from_int m) \"5\")))(assert (not b))",
        // Three digits read as at most 999.
        "(assert (str.in_re x (re.+ (re.range \"0\" \"9\"))))(assert (<= (str.len x) 3))\
         (assert (or b (>= (str.to_int x) 1000)))(assert (not b))",
        // A value that is not negative is written with a letter.
        "(assert (>= m 0))(assert (or b (= (str.len (str.from_int m)) 0)))(assert (not b))",
        "(assert (>= m 0))(assert (or b (= (str.from_int m) \"\")))(assert (not b))",
    ] {
        let script = format!("{CONVERSIONS}{assertions}(check-sat)");
        assert_eq!(answer(&script), ScriptAnswer::Unsat, "{assertions}");
    }
    // A leading zero, and a spelled digit against another value, need
    // conflicts the checks do not cover yet; neither is ever a model.
    for assertions in [
        "(assert (or b (= (str.from_int m) \"05\")))(assert (not b))",
        "(assert (= (str.at x 0) \"7\"))(assert (or b (= (str.to_int (str.at x 0)) 8)))(assert (not b))",
    ] {
        assert!(!matches!(bounded(assertions), ScriptAnswer::Sat), "{assertions}");
    }
}

#[test]
fn a_script_the_length_kernel_declines_goes_to_the_extended_skeleton() {
    // The length kernel takes word literals only as top-level conjuncts.
    let script = "(declare-const x String)(assert (or (= x \"ab\") (= x \"abc\")))\
                  (assert (> (str.len x) 2))(check-sat)";
    assert_eq!(answer(script), ScriptAnswer::Sat);
}

#[test]
fn a_planted_false_original_vetoes_an_extended_sat() {
    // The planted letter makes the length 3.
    let script = script("(assert (or b (= (str.len x) 2)))(assert (not b))");
    super::super::driver::PLANTED.with(|planted| planted.set(true));
    let planted = answer(&script);
    super::super::driver::PLANTED.with(|planted| planted.set(false));
    assert!(
        matches!(&planted, ScriptAnswer::Unknown(UnknownWhy::Boolean(reason)) if reason.contains("vetoed")),
        "{planted:?}"
    );
}

#[test]
fn a_comparison_without_unknowns_folds_and_one_value_implies_its_atoms() {
    // The two sides differ by a constant: no integer atom is left.
    let folded = extended("(assert (> (str.len x) (- (str.len x) 1)))").unwrap();
    assert!(!folded.atoms.iter().any(|atom| atom.integer));
    // Two values of one unknown exclude each other.
    let values = extended("(assert (or (= n 1) (= n 0)))").unwrap();
    let vars: Vec<Var> = values.atoms.iter().map(|atom| atom.var).collect();
    let [one, zero] = vars[..] else {
        panic!("{:?}", values.atoms);
    };
    let exclusion = |clause: &Vec<Lit>| {
        clause.len() == 2 && clause.contains(&one.neg()) && clause.contains(&zero.neg())
    };
    assert!(values.lemmas.iter().any(exclusion), "{:?}", values.lemmas);
}

#[test]
fn a_lazy_reduction_is_added_only_when_its_term_is_reached() {
    // The replace's value decides the answer: without its reduction the
    // variable is unconstrained and every model is vetoed.
    let script = script(
        "(assert (= y (str.replace x \"a\" \"b\")))(assert (str.in_re x (str.to_re \"ca\")))",
    );
    assert_eq!(answer(&script), ScriptAnswer::Sat);
}

#[test]
fn an_atom_whose_clauses_hold_without_it_is_left_out_of_the_query() {
    let skeleton = extended("(assert (or (= x \"a\") (> (str.len x) 0)))").unwrap();
    // Both atoms true and the encoding's own variables false: a model.
    let atoms: Vec<Var> = skeleton.atoms.iter().map(|atom| atom.var).collect();
    let value = |literal: Lit| atoms.contains(&literal.var()) != literal.is_negated();
    let kept = relevant(&skeleton.clauses, &skeleton, value);
    assert_eq!(kept, vec![true, false]);
}

#[test]
fn the_substring_reduction_pins_the_prefix_length_to_the_start() {
    let skeleton = extended("(assert (= y (str.substr x 1 2)))").unwrap();
    let prefix = |atom: &&Atom| match &atom.positive {
        Form::List(items) => match &items[..] {
            [Form::Sym(eq), Form::List(length), Form::Num(one)] => {
                eq == "="
                    && one == "1"
                    && matches!(&length[..], [Form::Sym(len), Form::Sym(k)]
                        if len == "str.len" && k.starts_with("fresh|"))
            }
            _ => false,
        },
        _ => false,
    };
    let atom = skeleton.atoms.iter().find(prefix).expect("a prefix atom");
    assert!(
        skeleton
            .lemmas
            .iter()
            .any(|clause| clause.len() == 2 && clause.contains(&atom.var.pos())),
        "{:?}",
        skeleton.lemmas
    );
}

#[test]
fn a_word_conflict_is_learned_over_its_alignments_not_the_whole_assignment() {
    // Both contains splits first put their letter at index 0; blocking the
    // whole assignment would leave none.
    let script = script(
        "(assert (str.contains x \"b\"))(assert (str.contains x \"E\"))\
         (assert (str.contains x \"c\"))(assert (< (str.len x) 4))\
         (assert (not (str.prefixof \"b\" x)))(assert (not (str.prefixof \"E\" x)))",
    );
    assert_eq!(answer(&script), ScriptAnswer::Sat);
}

#[test]
fn a_model_past_32_assignments_is_found_within_the_bound() {
    // Each d_k false forces a length at most k against the length above
    // 250; the search refutes a few of them per assignment.
    let mut assertions =
        String::from("(assert (> (str.len x) 250))(assert (str.contains x \"a\"))");
    let mut declarations = String::new();
    for k in 1..=120 {
        declarations.push_str(&format!("(declare-const d{k} Bool)"));
        assertions.push_str(&format!("(assert (or (<= (str.len x) {k}) d{k}))"));
    }
    let script = format!("{declarations}{}", script(&assertions));
    assert_eq!(answer(&script), ScriptAnswer::Sat);
}

#[test]
fn a_model_past_ten_assignments_is_found_within_the_bound() {
    let script = script(
        "(assert (str.contains x \"ab\"))(assert (str.contains x \"bc\"))\
         (assert (str.contains x \"cd\"))(assert (str.contains x \"de\"))\
         (assert (< (str.len x) 6))",
    );
    assert_eq!(answer(&script), ScriptAnswer::Sat);
}

#[test]
fn a_negated_order_is_the_opposite_order() {
    let (a, b) = (Form::Sym("a".into()), Form::Sym("b".into()));
    for (relation, opposite) in [(">", "<="), (">=", "<"), ("<", ">="), ("<=", ">")] {
        assert_eq!(
            boolean_terms::negated_comparison(relation, a.clone(), b.clone()),
            Form::List(vec![Form::Sym(opposite.into()), a.clone(), b.clone()])
        );
    }
    let equal = Form::List(vec![Form::Sym("=".into()), a.clone(), b.clone()]);
    assert_eq!(
        boolean_terms::negated_comparison("=", a, b),
        Form::List(vec![Form::Sym("not".into()), equal])
    );
    let script = script(
        "(assert (or b (not (> (str.len x) 2))))(assert (not b))\
                         (assert (not (< (str.len x) 2)))",
    );
    assert_eq!(answer(&script), ScriptAnswer::Sat);
}

#[test]
fn a_checked_initial_refutation_is_published() {
    assert_eq!(
        answer(&script("(assert (> n 1))(assert (not (> n 1)))")),
        ScriptAnswer::Unsat
    );
}

#[test]
fn only_integer_conflicts_leave_pending_blocking_clauses() {
    for integer_conflict in [false, true] {
        let mut sink = RefutationSink::new(Vec::new());
        let receipt = sink.receipt();
        let clause = [Var(2).neg(), Var(1).pos(), Var(2).neg()];
        seed_blocking(&mut sink, &clause, integer_conflict);
        let receipt = receipt.borrow();
        assert_eq!(receipt.inputs, 0);
        assert_eq!(receipt.unjustified, usize::from(!integer_conflict));
        if integer_conflict {
            assert_eq!(receipt.pending, vec![vec![Var(1).pos(), Var(2).neg()]]);
        } else {
            assert!(receipt.pending.is_empty());
        }
    }
}

#[test]
fn nonconstant_predicates_find_models_of_the_parsed_assertions() {
    for (predicate, needle) in [
        ("(str.contains x y)", "b"),
        ("(str.prefixof y x)", "a"),
        ("(str.suffixof y x)", "c"),
        ("(str.contains x y)", ""),
        ("(str.prefixof y x)", ""),
        ("(str.suffixof y x)", ""),
    ] {
        let input = script(&format!(
            "(assert (= x \"abc\"))(assert (= y \"{needle}\"))(assert {predicate})"
        ));
        assert_eq!(answer(&input), ScriptAnswer::Sat, "{input}");
    }
}

#[test]
fn nonconstant_pattern_replacements_find_checked_models() {
    for (subject, needle, replacement, result) in [
        ("ababa", "ba", "Z", "aZba"),
        ("abc", "", "Z", "Zabc"),
        ("abc", "q", "Z", "abc"),
        ("aaa", "aa", "", "a"),
    ] {
        let input = script(&format!(
            "(assert (= x \"{subject}\"))(assert (= y \"{needle}\"))\
             (assert (= (str.replace x y \"{replacement}\") \"{result}\"))"
        ));
        assert_eq!(answer(&input), ScriptAnswer::Sat, "{input}");
    }
    let input = script(
        "(assert (= x \"aba\"))\
         (assert (str.in_re y (re.union (str.to_re \"a\") (str.to_re \"q\"))))\
         (assert (= (str.replace x y \"Z\") \"Zba\"))",
    );
    assert_eq!(answer(&input), ScriptAnswer::Sat, "{input}");
}

#[test]
fn nonconstant_pattern_indices_find_checked_models() {
    for (subject, needle, start, result) in [
        ("ababa", "ba", "0", "1"),
        ("ababa", "ba", "2", "3"),
        ("aaa", "aa", "0", "0"),
        ("abc", "", "3", "3"),
        ("abc", "q", "0", "(- 1)"),
        ("abc", "a", "(- 1)", "(- 1)"),
        ("abc", "", "4", "(- 1)"),
    ] {
        let input = script(&format!(
            "(assert (= x \"{subject}\"))(assert (= y \"{needle}\"))\
             (assert (= (str.indexof x y {start}) {result}))"
        ));
        assert_eq!(answer(&input), ScriptAnswer::Sat, "{input}");
    }
    let input = script(
        "(assert (= x \"cab\"))\
         (assert (str.in_re y (re.union (str.to_re \"a\") (str.to_re \"b\"))))\
         (assert (= (str.indexof x y 0) 1))",
    );
    assert_eq!(answer(&input), ScriptAnswer::Sat, "{input}");
}

#[test]
fn nonconstant_pattern_candidates_do_not_supply_refutations() {
    for assertions in [
        "(assert (= x \"ababa\"))(assert (= y \"ba\"))\
         (assert (= (str.indexof x y 0) 3))",
        "(assert (= x \"aba\"))(assert (= y \"a\"))\
         (assert (= (str.replace x y \"Z\") \"abZ\"))",
    ] {
        let input = script(assertions);
        let lowered = lowered_text(&input).unwrap();
        let candidate = extended_skeleton(&lowered).unwrap();
        assert!(reductions::check(&lowered, &candidate, &live()).is_err());
        assert!(
            matches!(answer(&input), ScriptAnswer::Unknown(_)),
            "{input}"
        );
    }
}

#[test]
fn nonconstant_predicate_witnesses_do_not_supply_refutations() {
    for predicate in [
        "(str.contains x y)",
        "(str.prefixof y x)",
        "(str.suffixof y x)",
    ] {
        let lowered = lowered_text(&script(&format!("(assert {predicate})"))).unwrap();
        let candidate = extended_skeleton(&lowered).unwrap();
        assert!(reductions::check(&lowered, &candidate, &live()).is_err());
    }
    for constraints in [
        "(assert (= x \"abc\"))(assert (= y \"z\"))(assert (str.contains x y))",
        "(assert (= x \"abc\"))(assert (= y \"b\"))(assert (not (str.contains x y)))",
    ] {
        let result = answer(&script(constraints));
        assert_eq!(result, ScriptAnswer::Unsat);
    }
}

#[test]
fn constant_divisors_find_exact_models() {
    for (term, value) in [
        ("(div n 10)", "2"),
        ("(mod n 10)", "3"),
        ("(div (- n) 10)", "(- 3)"),
        ("(mod (- n) 10)", "7"),
        ("(div n (- 10))", "(- 2)"),
        ("(mod n (- 10))", "3"),
        ("(div n 2 3)", "3"),
        ("(div 23 2 3)", "3"),
        ("(div (- 23) (- 10))", "3"),
        ("(mod (- 23) (- 10))", "7"),
        ("(mod 100000000000000000000000000000000000003 10)", "3"),
    ] {
        let assertions =
            format!("(assert (= n 23))(assert (= x \"a\"))(assert (= {term} {value}))");
        assert_eq!(answer(&script(&assertions)), ScriptAnswer::Sat, "{term}");
    }
}

#[test]
fn constant_divisor_candidates_do_not_supply_refutations() {
    for term in ["(div n 10)", "(mod n 10)"] {
        let lowered = lowered_text(&script(&format!(
            "(assert (= n 23))(assert (= x \"a\"))(assert (= {term} 99))"
        )))
        .unwrap();
        let candidate = extended_skeleton(&lowered).unwrap();
        assert!(reductions::check(&lowered, &candidate, &live()).is_err());
        assert!(matches!(
            answer(&script(&format!(
                "(assert (= n 23))(assert (= x \"a\"))(assert (= {term} 99))"
            ))),
            ScriptAnswer::Unknown(_)
        ));
    }
    assert!(matches!(
        answer(&script("(assert (= x \"a\"))(assert (= (div n 0) 1))")),
        ScriptAnswer::Unknown(_)
    ));
}

#[test]
fn constant_divisors_preserve_operand_and_zero_refusals() {
    for term in [
        "(div n)",
        "(mod n)",
        "(mod n 2 3)",
        "(div n 0)",
        "(mod n 0)",
        "(div 7 0)",
        "(mod 7 0)",
        "(div x 2)",
    ] {
        assert!(
            extended(&format!("(assert (= {term} 1))")).is_err(),
            "{term}"
        );
    }
}

#[test]
fn variable_divisors_find_euclidean_candidates() {
    for (divisor, quotient, remainder) in
        [("3", "2", "1"), ("(- 3)", "(- 2)", "1"), ("8", "0", "7")]
    {
        let input = format!("(declare-const d Int){}", script(&format!(
            "(assert (= n 7))(assert (= d {divisor}))(assert (= x \"a\"))(assert (= (div n d) {quotient}))(assert (= (mod n d) {remainder}))"
        )));
        assert_eq!(answer(&input), ScriptAnswer::Sat, "{input}");
    }
}

#[test]
fn variable_divisor_search_exhaustion_does_not_refute_the_source() {
    for divisor in ["0", "1"] {
        let input = format!("(declare-const d Int){}", script(&format!(
            "(assert (= n 100))(assert (= d {divisor}))(assert (= x \"a\"))(assert (= (div n d) 100))"
        )));
        let lowered = lowered_text(&input).unwrap();
        let candidate = extended_skeleton(&lowered).unwrap();
        assert!(reductions::check(&lowered, &candidate, &live()).is_err());
        assert!(
            matches!(answer(&input), ScriptAnswer::Unknown(_)),
            "{input}"
        );
    }
}

#[test]
fn fixed_concatenation_predicates_reach_checked_answers() {
    for (predicate, answer) in [
        ("(str.contains (str.++ x x) y)", ScriptAnswer::Sat),
        ("(not (str.contains (str.++ x x) y))", ScriptAnswer::Unsat),
        ("(str.prefixof y x)", ScriptAnswer::Unsat),
        ("(str.suffixof y x)", ScriptAnswer::Sat),
    ] {
        let text = format!(
            r#"(declare-const x String)(declare-const y String)
            (assert (= x "a\u{{3bb}}"))(assert (= y "\u{{3bb}}"))(assert {predicate})"#
        );
        assert_eq!(
            super::super::driver::decide_script(&text, &live()).unwrap(),
            answer,
            "{text}"
        );
    }
}

#[test]
fn ground_search_agrees_with_literal_windows_including_unicode_and_empty_patterns() {
    let words: Vec<Vec<CodePoint>> = (0..=5)
        .flat_map(|length| {
            (0..1 << length).map(move |bits| {
                (0..length)
                    .map(|index| {
                        CodePoint::new(if bits & (1 << index) == 0 { 97 } else { 955 }).unwrap()
                    })
                    .collect()
            })
        })
        .collect();
    for word in &words {
        for pattern in &words {
            for from in 0..=word.len() + 1 {
                let expected =
                    (from..=word.len()).find(|&index| word[index..].starts_with(pattern));
                let term = Form::List(vec![
                    Form::Sym("str.indexof".into()),
                    Form::Str(word.clone()),
                    Form::Str(pattern.clone()),
                    Form::Num(from.to_string()),
                ]);
                let expected = expected.map_or(-1, |index| index as i64);
                assert_eq!(
                    boolean_terms::ground(&term),
                    Some(boolean_terms::Ground::Int(expected.into()))
                );
            }
        }
    }
}

#[test]
fn replacement_identities_preserve_empty_pattern_and_no_match_semantics() {
    for text in [
        r#"(declare-const x String)(declare-const y String)(assert (not (= (str.++ "B" x) (str.replace x "" (str.replace "B" "A" y)))))"#,
        r#"(declare-const x String)(assert (not (= x (str.replace_all x "" "\u{3bb}"))))"#,
        r#"(declare-const x String)(assert (not (= x (str.replace x "\u{3bb}" "\u{3bb}"))))"#,
    ] {
        assert_eq!(answer(text), ScriptAnswer::Unsat, "{text}");
    }
    for text in [
        r#"(declare-const x String)(assert (= x "a"))(assert (= (str.replace x "" "\u{3bb}") "\u{3bb}a"))"#,
        r#"(declare-const x String)(assert (= x "aaa"))(assert (= (str.replace_all x "aa" "b") "ba"))"#,
        r#"(declare-const x String)(assert (= x "a"))(assert (= (str.replace_all x "a" "aa") "aa"))"#,
    ] {
        assert_eq!(answer(text), ScriptAnswer::Sat, "{text}");
    }
}

#[test]
fn unary_replacement_subjects_have_the_same_substrings_and_prefixes() {
    assert_eq!(
        answer(
            r#"(declare-const x String)(declare-const y String)
        (assert (not (= (str.prefixof x (str.replace "B" y "B"))
        (str.contains (str.replace "B" y "B") x))))"#
        ),
        ScriptAnswer::Unsat
    );
    assert_ne!(
        answer(
            r#"(declare-const x String)(declare-const y String)
        (assert (not (= (str.prefixof x (str.replace "B" y "C"))
        (str.contains (str.replace "B" y "C") x))))"#
        ),
        ScriptAnswer::Unsat
    );
}

#[test]
fn substring_first_character_rewrites_keep_the_start_and_count_guards() {
    for assertions in [
        r#"(assert (= (str.at x 0) "a"))(assert (> n 0))
            (assert (= (str.at (str.substr x 0 n) 0) "b"))"#,
        r#"(assert (not (= (str.at (str.substr x 0 n) 0)
            (ite (and (>= 0 0) (> n 0)) (str.at x 0) ""))))"#,
        r#"(assert (not (= (str.at (str.substr x (- 1) n) 0) "")))"#,
        r#"(assert (not (= (str.at (str.substr x n 0) 0) "")))"#,
    ] {
        assert_eq!(
            answer(&script(assertions)),
            ScriptAnswer::Unsat,
            "{assertions}"
        );
    }
    for assertions in [
        r#"(assert (= x "ab"))(assert (= n 1))
            (assert (= (str.at (str.substr x 1 n) 0) "b"))"#,
        r#"(assert (= x "\u{1f600}a"))(assert (= n 100))
            (assert (= (str.at (str.substr x 1 n) 0) "a"))"#,
    ] {
        assert_eq!(
            answer(&script(assertions)),
            ScriptAnswer::Sat,
            "{assertions}"
        );
    }
}

#[test]
fn character_count_conflicts_are_checked_before_blocking_word_failures() {
    let text = r#"(declare-const x String)(declare-const y String)(declare-const z String)(declare-const w String)
        (assert (= x (str.++ "prefix" y "suffix")))
        (assert (str.in_re y (re.* (re.range "a" "z"))))
        (assert (= x (str.++ z ":" w)))
        (assert (> (str.len x) 5))"#;
    assert_eq!(answer(text), ScriptAnswer::Unsat);
    let changed = text.replace("(re.range \"a\" \"z\")", "re.allchar");
    assert_ne!(answer(&changed), ScriptAnswer::Unsat);
}
