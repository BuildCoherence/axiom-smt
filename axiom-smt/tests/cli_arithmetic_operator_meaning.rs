//! Every operator the arithmetic lanes admit, at each legal arity from one to four, through the real
//! binary against its SMT-LIB meaning: `+`, `*`, `/` and `div` associate to the left, `-` is
//! negation with one operand and associates to the left otherwise, `=`, `<`, `<=`, `>` and `>=`
//! chain over adjacent pairs, `distinct` is pairwise, `and`, `or` and `xor` associate to the left,
//! `=>` to the right, and `mod`, `abs`, `not` and `ite` have their fixed arities. The operands are
//! declared constants pinned to values, so each operator is lowered over terms rather than folded
//! as a constant; the expected value is computed here, independently of the solver. A script that
//! asserts the operator equal to its meaning must be `sat` and one that asserts it different must
//! be `unsat`. The Real lane refuses an n-ary `distinct` (`unknown`), the only answer other than the
//! meaning a case may give.

use std::io::{ErrorKind, Write};
use std::process::{Command, Stdio};

fn answer(script: &str) -> String {
    let mut child = Command::new(env!("CARGO_BIN_EXE_axiom-smt"))
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    if let Err(error) = child.stdin.take().unwrap().write_all(script.as_bytes()) {
        assert_eq!(error.kind(), ErrorKind::BrokenPipe, "{error}");
    }
    let output = child.wait_with_output().unwrap();
    String::from_utf8(output.stdout)
        .unwrap()
        .lines()
        .next()
        .unwrap_or_default()
        .to_owned()
}

/// An exact rational over `i128`, kept in lowest terms with a positive denominator.
#[derive(Clone, Copy, Debug, PartialEq)]
struct Q(i128, i128);

fn gcd(a: i128, b: i128) -> i128 {
    if b == 0 {
        a.abs()
    } else {
        gcd(b, a % b)
    }
}

impl Q {
    fn new(numerator: i128, denominator: i128) -> Self {
        let g = gcd(numerator, denominator) * denominator.signum();
        Q(numerator / g, denominator / g)
    }
    fn int(value: i128) -> Self {
        Q(value, 1)
    }
    fn add(self, other: Q) -> Q {
        Q::new(self.0 * other.1 + other.0 * self.1, self.1 * other.1)
    }
    fn sub(self, other: Q) -> Q {
        self.add(Q(-other.0, other.1))
    }
    fn mul(self, other: Q) -> Q {
        Q::new(self.0 * other.0, self.1 * other.1)
    }
    fn div(self, other: Q) -> Q {
        Q::new(self.0 * other.1, self.1 * other.0)
    }
    fn less(self, other: Q) -> bool {
        self.0 * other.1 < other.0 * self.1
    }
    /// The literal of this value in `sort`: a numeral, a decimal or a quotient, negated below zero.
    fn literal(self, sort: &str) -> String {
        let magnitude = if sort == "Int" {
            assert_eq!(self.1, 1);
            self.0.abs().to_string()
        } else if self.1 == 1 {
            format!("{}.0", self.0.abs())
        } else {
            format!("(/ {}.0 {}.0)", self.0.abs(), self.1)
        };
        if self.0 < 0 {
            format!("(- {magnitude})")
        } else {
            magnitude
        }
    }
}

/// Euclidean `div` and `mod`, as SMT-LIB defines them: the remainder is never negative.
fn euclid(numerator: i128, divisor: i128) -> (i128, i128) {
    let remainder = numerator.rem_euclid(divisor);
    ((numerator - remainder) / divisor, remainder)
}

struct Lane {
    logic: &'static str,
    sort: &'static str,
}

const REAL: Lane = Lane {
    logic: "QF_LRA",
    sort: "Real",
};
const INTEGER: Lane = Lane {
    logic: "QF_LIA",
    sort: "Int",
};

/// The script asserting `term` equal to `expected` or, with `negated`, different, over the
/// constants `x0 ...` of the lane's sort and `p0 ...` of Bool pinned to their values. A script
/// without numbers pins one, since the Real lane answers only scripts with arithmetic.
fn script(
    lane: &Lane,
    numbers: &[Q],
    booleans: &[bool],
    term: &str,
    expected: &str,
    negated: bool,
) -> String {
    let mut text = format!("(set-logic {})\n", lane.logic);
    if numbers.is_empty() {
        text.push_str(&format!(
            "(declare-fun r () {sort})(assert (= r {}))\n",
            Q::int(1).literal(lane.sort),
            sort = lane.sort
        ));
    }
    for (index, value) in numbers.iter().enumerate() {
        text.push_str(&format!(
            "(declare-fun x{index} () {sort})(assert (= x{index} {}))\n",
            value.literal(lane.sort),
            sort = lane.sort
        ));
    }
    for (index, value) in booleans.iter().enumerate() {
        text.push_str(&format!("(declare-fun p{index} () Bool)\n"));
        text.push_str(&if *value {
            format!("(assert p{index})\n")
        } else {
            format!("(assert (not p{index}))\n")
        });
    }
    let relation = if negated { "distinct" } else { "=" };
    text.push_str(&format!(
        "(assert ({relation} {term} {expected}))\n(check-sat)\n"
    ));
    text
}

/// Runs both polarities of one case: the meaning must be `sat`, its negation `unsat`; `refused`
/// also admits `unknown` for both.
fn case(
    lane: &Lane,
    numbers: &[Q],
    booleans: &[bool],
    term: &str,
    expected: &str,
    refused: bool,
    failures: &mut Vec<String>,
) {
    for (negated, wanted) in [(false, "sat"), (true, "unsat")] {
        let text = script(lane, numbers, booleans, term, expected, negated);
        let got = answer(&text);
        if got != wanted && !(refused && got == "unknown") {
            failures.push(format!(
                "{} {term} expected {wanted}, got {got:?}:\n{text}",
                lane.logic
            ));
        }
    }
}

fn variables(count: usize) -> Vec<String> {
    (0..count).map(|index| format!("x{index}")).collect()
}

fn values(lane: &Lane, count: usize, seed: i128) -> Vec<Q> {
    (0..count as i128)
        .map(|index| {
            let numerator = (seed * 7 + index * 5) % 13 - 6;
            if lane.sort == "Int" {
                Q::int(numerator)
            } else {
                Q::new(numerator, 1 + (seed + index) % 3)
            }
        })
        .collect()
}

/// `+`, `-` (from one operand), `*` and, by lane, `/` or `div`, then `mod` and `abs`.
fn arithmetic(lane: &Lane, failures: &mut Vec<String>) {
    for arity in 1..=4usize {
        for seed in 0..3 {
            let xs = values(lane, arity, seed);
            let names = variables(arity);
            // Constant operands after the first keep products and quotients linear.
            let divisors: Vec<Q> = (1..arity as i128)
                .map(|index| {
                    let value = 2 + (seed + index) % 3;
                    Q::int(if index % 2 == 0 { -value } else { value })
                })
                .collect();
            let constants: Vec<String> = divisors.iter().map(|d| d.literal(lane.sort)).collect();
            if arity >= 2 {
                let sum = xs.iter().skip(1).fold(xs[0], |total, &x| total.add(x));
                let term = format!("(+ {})", names.join(" "));
                case(
                    lane,
                    &xs,
                    &[],
                    &term,
                    &sum.literal(lane.sort),
                    false,
                    failures,
                );
                let product = divisors.iter().fold(xs[0], |total, &d| total.mul(d));
                let term = format!("(* {} {})", names[0], constants.join(" "));
                case(
                    lane,
                    &xs[..1],
                    &[],
                    &term,
                    &product.literal(lane.sort),
                    false,
                    failures,
                );
                if lane.sort == "Real" {
                    let quotient = divisors.iter().fold(xs[0], |total, &d| total.div(d));
                    let term = format!("(/ {} {})", names[0], constants.join(" "));
                    case(
                        lane,
                        &xs[..1],
                        &[],
                        &term,
                        &quotient.literal(lane.sort),
                        false,
                        failures,
                    );
                } else {
                    let quotient = divisors
                        .iter()
                        .fold(xs[0].0, |total, d| euclid(total, d.0).0);
                    let term = format!("(div {} {})", names[0], constants.join(" "));
                    case(
                        lane,
                        &xs[..1],
                        &[],
                        &term,
                        &Q::int(quotient).literal(lane.sort),
                        false,
                        failures,
                    );
                }
            }
            let difference = if arity == 1 {
                Q::int(0).sub(xs[0])
            } else {
                xs.iter().skip(1).fold(xs[0], |total, &x| total.sub(x))
            };
            let term = format!("(- {})", names.join(" "));
            case(
                lane,
                &xs,
                &[],
                &term,
                &difference.literal(lane.sort),
                false,
                failures,
            );
            if lane.sort == "Int" && arity == 2 {
                let remainder = euclid(xs[0].0, divisors[0].0).1;
                let term = format!("(mod {} {})", names[0], constants[0]);
                case(
                    lane,
                    &xs[..1],
                    &[],
                    &term,
                    &Q::int(remainder).literal(lane.sort),
                    false,
                    failures,
                );
            }
            if lane.sort == "Int" && arity == 1 {
                let term = format!("(abs {})", names[0]);
                let value = Q::int(xs[0].0.abs());
                case(
                    lane,
                    &xs,
                    &[],
                    &term,
                    &value.literal(lane.sort),
                    false,
                    failures,
                );
            }
        }
    }
}

/// `=`, `<`, `<=`, `>`, `>=` and `distinct` over numbers, at two to four operands, over value
/// vectors with equal, rising and falling neighbours.
fn comparisons(lane: &Lane, failures: &mut Vec<String>) {
    let patterns: [&[i128]; 8] = [
        &[1, 2, 3, 4],
        &[4, 3, 2, 1],
        &[1, 1, 1, 1],
        &[1, 2, 2, 3],
        &[3, 2, 2, 1],
        &[1, 3, 2, 4],
        &[2, 1, 3, 1],
        &[1, 2, 3, 1],
    ];
    for arity in 2..=4usize {
        for pattern in patterns {
            let xs: Vec<Q> = pattern[..arity].iter().map(|&v| Q::int(v)).collect();
            let names = variables(arity).join(" ");
            let pairs: Vec<(Q, Q)> = xs.windows(2).map(|w| (w[0], w[1])).collect();
            let chains = [
                ("=", pairs.iter().all(|(a, b)| a == b)),
                ("<", pairs.iter().all(|(a, b)| a.less(*b))),
                ("<=", pairs.iter().all(|(a, b)| !b.less(*a))),
                (">", pairs.iter().all(|(a, b)| b.less(*a))),
                (">=", pairs.iter().all(|(a, b)| !a.less(*b))),
            ];
            for (operator, meaning) in chains {
                let term = format!("({operator} {names})");
                case(lane, &xs, &[], &term, &meaning.to_string(), false, failures);
            }
            let distinct = (0..arity).all(|i| (i + 1..arity).all(|j| xs[i] != xs[j]));
            let term = format!("(distinct {names})");
            let refused = lane.sort == "Real" && arity > 2;
            case(
                lane,
                &xs,
                &[],
                &term,
                &distinct.to_string(),
                refused,
                failures,
            );
        }
    }
}

/// `not`, `and`, `or`, `xor`, `=>`, `=` and `distinct` over Booleans and `ite` over both sorts,
/// over every vector of truth values.
fn connectives(lane: &Lane, failures: &mut Vec<String>) {
    for arity in 1..=4usize {
        for bits in 0..1u32 << arity {
            let ps: Vec<bool> = (0..arity).map(|i| bits >> i & 1 == 1).collect();
            let names = (0..arity)
                .map(|i| format!("p{i}"))
                .collect::<Vec<_>>()
                .join(" ");
            let mut operators: Vec<(&str, bool, bool)> = Vec::new();
            if arity == 1 {
                operators.push(("not", !ps[0], false));
            } else {
                operators.push(("and", ps.iter().all(|&p| p), false));
                operators.push(("or", ps.iter().any(|&p| p), false));
                operators.push(("xor", ps.iter().fold(false, |a, &p| a ^ p), false));
                let implies = ps[..arity - 1]
                    .iter()
                    .rev()
                    .fold(ps[arity - 1], |result, &p| !p || result);
                operators.push(("=>", implies, false));
                operators.push(("=", ps.windows(2).all(|w| w[0] == w[1]), false));
                let distinct = (0..arity).all(|i| (i + 1..arity).all(|j| ps[i] != ps[j]));
                operators.push(("distinct", distinct, lane.sort == "Real" && arity > 2));
            }
            for (operator, meaning, refused) in operators {
                let term = format!("({operator} {names})");
                case(
                    lane,
                    &[],
                    &ps,
                    &term,
                    &meaning.to_string(),
                    refused,
                    failures,
                );
            }
            if arity == 1 {
                let xs = [Q::int(3), Q::int(-2)];
                let term = "(ite p0 x0 x1)".to_string();
                let value = if ps[0] { xs[0] } else { xs[1] };
                case(
                    lane,
                    &xs,
                    &ps,
                    &term,
                    &value.literal(lane.sort),
                    false,
                    failures,
                );
            }
        }
    }
}

fn run(lane: &Lane, check: fn(&Lane, &mut Vec<String>)) {
    let mut failures = Vec::new();
    check(lane, &mut failures);
    assert!(
        failures.is_empty(),
        "{} cases differ from their meaning:\n{}",
        failures.len(),
        failures.join("\n")
    );
}

#[test]
fn real_lane_arithmetic_operators_keep_their_meaning_at_every_arity() {
    run(&REAL, arithmetic);
}

#[test]
fn integer_lane_arithmetic_operators_keep_their_meaning_at_every_arity() {
    run(&INTEGER, arithmetic);
}

#[test]
fn real_lane_comparisons_keep_their_meaning_at_every_arity() {
    run(&REAL, comparisons);
}

#[test]
fn integer_lane_comparisons_keep_their_meaning_at_every_arity() {
    run(&INTEGER, comparisons);
}

#[test]
fn real_lane_connectives_keep_their_meaning_at_every_arity() {
    run(&REAL, connectives);
}

#[test]
fn integer_lane_connectives_keep_their_meaning_at_every_arity() {
    run(&INTEGER, connectives);
}
