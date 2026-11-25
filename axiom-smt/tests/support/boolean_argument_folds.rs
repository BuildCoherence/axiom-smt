//! Boolean arguments of uninterpreted functions beside their fold spellings. Every script has its
//! answers by construction, and one constant of the uninterpreted sort, so no symmetric orbit.

const PRELUDE: &str =
    "(set-logic QF_UF)(declare-sort U 0)(declare-const p Bool)(declare-const q Bool)\
(declare-const r Bool)(declare-const a U)(declare-fun f (Bool) U)(declare-fun g (Bool) Bool)\
(declare-fun h (Bool) Bool)(declare-fun k (Bool) U)(declare-fun t (Bool Bool Bool) Bool)\
(define-fun m ((x Bool) (y U)) U (f x))";

/// Spellings equivalent to `{x}`.
const IDENTITY: &[&str] = &[
    "(= {x} true)",
    "(= true {x})",
    "(and {x} true)",
    "(and true {x})",
    "(or {x} false)",
    "(or false {x})",
    "(and {x} {x})",
    "(or {x} {x})",
    "(not (not {x}))",
    "(ite {x} true false)",
    "(ite true {x} false)",
    "(ite false true {x})",
    "(ite r {x} {x})",
    "(xor {x} false)",
    "(xor false {x})",
    "(=> true {x})",
    "(distinct {x} false)",
    "(distinct false {x})",
    "(= false (not {x}))",
    "(= (not {x}) false)",
    "(= {x} true true)",
    "(= (= {x} true) true)",
    "(= true (= true {x}))",
    "(= (= {x} false) false)",
];

/// Spellings equivalent to `(not {x})`.
const NEGATION: &[&str] = &[
    "(not {x})",
    "(= {x} false)",
    "(= false {x})",
    "(xor {x} true)",
    "(xor true {x})",
    "(distinct {x} true)",
    "(distinct true {x})",
    "(=> {x} false)",
    "(ite {x} false true)",
    "(= (not {x}) true)",
    "(= true (not {x}))",
    "(= (= {x} true) false)",
];

const TERMS: &[&str] = &[
    "p",
    "(not p)",
    "(and p q)",
    "(or p q)",
    "(= p q)",
    "(ite p q r)",
    "(h p)",
    "(= a (k q))",
];

/// Each script with its name and the answer of every check.
pub fn cases() -> Vec<(String, String, Vec<&'static str>)> {
    let mut cases = Vec::new();
    let spellings = IDENTITY
        .iter()
        .map(|spelling| (spelling, true))
        .chain(NEGATION.iter().map(|spelling| (spelling, false)));
    for (spelling, identity) in spellings {
        for term in TERMS {
            let folded = spelling.replace("{x}", term);
            let negated = format!("(not {term})");
            let (same, other) = if identity {
                (*term, negated.as_str())
            } else {
                (negated.as_str(), *term)
            };
            let contradiction = if identity { "unsat" } else { "sat" };
            let bodies = [
                (
                    "pair",
                    format!("(assert (distinct (f {folded}) (f {same})))(check-sat)"),
                    vec!["unsat"],
                ),
                (
                    "split-false",
                    format!(
                        "(assert (not (= (f true) (f {folded}))))\
                         (assert (not (= (g false) (g {term}))))(check-sat)"
                    ),
                    vec![contradiction],
                ),
                (
                    "split-true",
                    format!(
                        "(assert (not (= (f false) (f {folded}))))\
                         (assert (not (= (g true) (g {term}))))(check-sat)"
                    ),
                    vec![contradiction],
                ),
                (
                    "nested",
                    format!("(assert (t false {folded} (t false false {term})))(check-sat)"),
                    vec!["sat"],
                ),
                (
                    "macro",
                    format!("(assert (distinct (m {folded} a) (f {same})))(check-sat)"),
                    vec!["unsat"],
                ),
                (
                    "macro-split",
                    format!(
                        "(assert (not (= (f false) (f {folded}))))\
                         (assert (distinct a (m {term} a)))(assert {other})(check-sat)"
                    ),
                    vec!["unsat"],
                ),
                (
                    "incremental",
                    format!(
                        "(push 1)(assert (distinct (f {folded}) (f {same})))(check-sat)(pop 1)\
                         (push 1)(assert (distinct (f {folded}) (f {other})))(check-sat)(pop 1)"
                    ),
                    vec!["unsat", "sat"],
                ),
            ];
            for (shape, body, expected) in bodies {
                cases.push((
                    format!("{shape} {folded}"),
                    format!("{PRELUDE}{body}"),
                    expected,
                ));
            }
        }
    }
    cases
}
