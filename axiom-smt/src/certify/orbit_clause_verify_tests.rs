//! Restriction clauses that name more members than the restriction locks: the clause must hold
//! every locked member, every member it names stays locked, and no accepted sequence of
//! restrictions makes a satisfiable query unsatisfiable.

use std::collections::HashMap;

use super::super::{
    CertificateOutcome, CertificateRule, CertificateSink, InputOccurrence, QfUfOrbitPermutationV1,
};
use super::orbit_normal_verify_tests::{captured, constant, reachable, Random, Stream};
use super::*;
use crate::query::QuerySnapshot;
use crate::term::Term;

#[derive(Clone, Debug)]
struct Attempt {
    /// The assertion that is the range of the candidate.
    range: usize,
    orbit: Vec<Term>,
    starts_block: bool,
    position: u32,
    candidate: Term,
    fresh: Term,
    /// The sides of the clause atoms as written.
    clause: Vec<(Term, Term)>,
    /// The operator of the clause atoms.
    relation: Operator,
}

/// Submits `attempts` to one checker; every attempt before the last must be accepted.
fn last_outcome(snapshot: &QuerySnapshot, attempts: &[Attempt]) -> CertificateOutcome {
    super::symmetry_memo_tests::assert_same_outcome(|| last_outcome_current(snapshot, attempts))
}

fn last_outcome_current(snapshot: &QuerySnapshot, attempts: &[Attempt]) -> CertificateOutcome {
    let mut stream = Stream::new(snapshot);
    let mut premises = HashMap::new();
    let mut block = None;
    let mut outcome = None;
    for (index, attempt) in attempts.iter().enumerate() {
        let premise = match premises.get(&attempt.range) {
            Some(&premise) => premise,
            None => {
                let range = &snapshot.assertions()[attempt.range];
                let root = stream.builder.step(CertificateRule::OriginalRoot {
                    occurrence: InputOccurrence::Assertion(range.id),
                    term: TermRef::Original(range.term),
                });
                let CertificateOutcome::Accepted(premise) = stream.checker.submit(root) else {
                    panic!("the range root is rejected");
                };
                premises.insert(attempt.range, premise);
                premise
            }
        };
        if attempt.starts_block {
            block = Some(stream.builder.begin_qf_uf_orbit_block_v1());
        }
        let orbit = attempt
            .orbit
            .iter()
            .copied()
            .map(TermRef::Original)
            .collect::<Vec<_>>();
        let count = orbit.len();
        let mut transposition = orbit.clone();
        transposition.swap(0, 1);
        let cycle = (0..count)
            .map(|position| orbit[(position + count - 1) % count])
            .collect::<Vec<_>>();
        let clause = attempt
            .clause
            .iter()
            .map(|&(left, right)| {
                let equality = stream.fresh(
                    snapshot.bool_sort(),
                    attempt.relation,
                    vec![TermRef::Original(left), TermRef::Original(right)],
                );
                Literal::positive(AtomRef::Term(equality))
            })
            .collect::<Vec<_>>();
        let step = stream.builder.qf_uf_orbit_restriction_v1(
            block.expect("a block is open"),
            attempt.position,
            QfUfOrbitPermutationV1 {
                members: orbit.into(),
                transposition: transposition.into(),
                cycle: cycle.into(),
            },
            premise,
            TermRef::Original(attempt.candidate),
            TermRef::Original(attempt.fresh),
            clause.into_boxed_slice(),
        );
        let result = stream.checker.submit(step);
        assert!(
            index + 1 == attempts.len() || matches!(result, CertificateOutcome::Accepted(_)),
            "replayed attempt {index} is rejected: {result:?}"
        );
        outcome = Some(result);
    }
    outcome.expect("at least one attempt")
}

/// The side of the first equality of a range assertion that is no member; the reader nests a
/// disjunction of several operands.
fn range_candidate(snapshot: &QuerySnapshot, range: usize, members: &[Term]) -> Term {
    let mut leaf = snapshot.term(snapshot.assertions()[range].term).unwrap();
    while leaf.operator == Operator::Or {
        leaf = snapshot.term(leaf.arguments[0]).unwrap();
    }
    match members.contains(&leaf.arguments[0]) {
        true => leaf.arguments[1],
        false => leaf.arguments[0],
    }
}

/// Tries each step of one block over `members` on top of the steps accepted before it. A step is
/// a range assertion, a fresh member and the constants its clause names.
fn accepted_steps(script: &str, members: &[&str], steps: &[(usize, &str, &[&str])]) -> Vec<bool> {
    let (session, snapshot) = captured(script);
    let named = |name: &str| constant(&session, &snapshot, name);
    let orbit = members.iter().map(|name| named(name)).collect::<Vec<_>>();
    let mut accepted = Vec::new();
    steps
        .iter()
        .map(|&(range, fresh, clause)| {
            let candidate = range_candidate(&snapshot, range, &orbit);
            let mut trial = accepted.clone();
            trial.push(Attempt {
                range,
                orbit: orbit.clone(),
                starts_block: accepted.is_empty(),
                position: accepted.len() as u32,
                candidate,
                fresh: named(fresh),
                clause: clause.iter().map(|name| (candidate, named(name))).collect(),
                relation: Operator::Equal,
            });
            let outcome = last_outcome(&snapshot, &trial);
            let passed = matches!(outcome, CertificateOutcome::Accepted(_));
            assert!(
                passed
                    || outcome
                        == CertificateOutcome::Rejected(CertificateError::InvalidSymmetryWitness),
                "{outcome:?}"
            );
            if passed {
                accepted = trial;
            }
            passed
        })
        .collect()
}

const FIVE: [&str; 5] = ["a", "b", "c", "d", "e"];

/// Ranges of `x`, `y` and `z` over five members, then `extra`.
fn five(extra: &str) -> String {
    let mut script = "(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-const c U)\
        (declare-const d U)(declare-const e U)(declare-const x U)(declare-const y U)\
        (declare-const z U)(declare-const w U)"
        .to_string();
    for candidate in ["x", "y", "z"] {
        script.push_str("(assert (or");
        for member in FIVE {
            script.push_str(&format!(" (= {candidate} {member})"));
        }
        script.push_str("))");
    }
    script + "(assert (= w w))" + extra
}

#[test]
fn a_clause_may_name_members_beyond_the_locked_ones_and_locks_them() {
    let plain = five("");
    for (steps, expected) in [
        (vec![(0, "a", &["a"][..])], vec![true]),
        (vec![(0, "b", &["a", "b"][..])], vec![true]),
        (vec![(0, "a", &["a", "c"][..])], vec![true]),
        (vec![(0, "c", &["a", "b", "c", "e"][..])], vec![true]),
        // A member that an earlier clause named stays locked.
        (
            vec![(0, "a", &["a", "b"][..]), (1, "c", &["a", "c"][..])],
            vec![true, false],
        ),
        (
            vec![(0, "a", &["a", "b"][..]), (1, "b", &["a", "b"][..])],
            vec![true, false],
        ),
        (
            vec![(0, "a", &["a", "b"][..]), (1, "c", &["a", "b", "c"][..])],
            vec![true, true],
        ),
        (
            vec![
                (0, "b", &["a", "b"][..]),
                (1, "d", &["a", "b", "d"][..]),
                (2, "c", &["a", "b", "c", "d"][..]),
            ],
            vec![true, true, true],
        ),
        (
            vec![
                (0, "b", &["a", "b"][..]),
                (1, "d", &["a", "b", "d"][..]),
                (2, "c", &["b", "c", "d"][..]),
            ],
            vec![true, true, false],
        ),
    ] {
        assert_eq!(accepted_steps(&plain, &FIVE, &steps), expected, "{steps:?}");
    }
}

#[test]
fn a_clause_is_refused_unless_it_is_an_ordered_set_of_members_with_the_fresh_one() {
    let plain = five("");
    for clause in [
        &[][..],
        &["b"],
        &["b", "a"],
        &["a", "a"],
        &["a", "b", "b"],
        &["a", "w"],
        &["w", "a"],
        &["a", "x"],
        &["a", "b", "c", "d", "e"],
    ] {
        assert_eq!(
            accepted_steps(&plain, &FIVE, &[(0, "a", clause)]),
            [false],
            "{clause:?}"
        );
    }
    // The fresh member is no member, or is already locked.
    assert_eq!(accepted_steps(&plain, &FIVE, &[(0, "w", &["a"])]), [false]);
    assert_eq!(
        accepted_steps(&plain, &FIVE, &[(0, "a", &["a"]), (1, "a", &["a"])]),
        [true, false]
    );
    assert_eq!(
        accepted_steps(&plain, &FIVE, &[(0, "a", &["a"]), (1, "a", &["a", "b"])]),
        [true, false]
    );
}

/// Whether the query of `script` has a model and none in which the clause of every step holds.
fn leaves_no_model(script: &str, members: &[&str], steps: &[(usize, &str, &[&str])]) -> bool {
    let (session, snapshot) = captured(script);
    let named = |name: &str| constant(&session, &snapshot, name);
    let orbit = members.iter().map(|name| named(name)).collect::<Vec<_>>();
    let universe = Universe::new(&snapshot, snapshot.term(orbit[0]).unwrap().sort);
    let mut models = universe.partitions();
    models.retain(|classes| {
        snapshot
            .assertions()
            .iter()
            .all(|assertion| holds(&snapshot, &universe, classes, assertion.term))
    });
    assert!(!models.is_empty(), "{script}");
    models.retain(|classes| {
        steps.iter().all(|&(range, _, clause)| {
            let candidate = universe.index[&range_candidate(&snapshot, range, &orbit)];
            clause
                .iter()
                .any(|name| classes[candidate] == classes[universe.index[&named(name)]])
        })
    });
    models.is_empty()
}

/// Each refused certificate below leaves its satisfiable query without a model, and each
/// accepted one keeps one.
#[test]
fn a_clause_that_omits_a_locked_or_a_depended_member_is_refused() {
    const THREE: [&str; 3] = ["a", "b", "c"];
    let check =
        |script: &str, members: &[&str], steps: &[(usize, &str, &[&str])], expected: &[bool]| {
            assert_eq!(
                accepted_steps(script, members, steps),
                expected,
                "{steps:?}"
            );
            assert_eq!(
                leaves_no_model(script, members, steps),
                expected.last() == Some(&false),
                "{steps:?}"
            );
        };
    // `x` and `y` are equal, so `y` is no member but the one `x` took.
    let equal = five("(assert (distinct a b c d e))(assert (= x y))");
    check(
        &equal,
        &FIVE,
        &[(0, "a", &["a"]), (1, "b", &["b"])],
        &[true, false],
    );
    check(
        &equal,
        &FIVE,
        &[(0, "a", &["a"]), (1, "b", &["a", "b"])],
        &[true, true],
    );
    // `x` and `y` differ, so `y` is not the member that `x` took.
    let different = five("(assert (not (= x y)))");
    check(
        &different,
        &FIVE,
        &[(0, "a", &["a"]), (1, "a", &["a"])],
        &[true, false],
    );
    check(
        &different,
        &FIVE,
        &[(0, "a", &["a"]), (1, "b", &["a", "b"])],
        &[true, true],
    );
    // The candidate `(g a)` depends on `a`.
    let applied = |fact: &str| {
        let mut script = "(declare-sort U 0)(declare-const a U)(declare-const b U)\
            (declare-const c U)(declare-fun g (U) U)"
            .to_string();
        for member in THREE {
            script_range(&mut script, &format!("(g {member})"), &THREE);
        }
        for member in THREE {
            script.push_str(&format!("(assert {})", fact.replace('M', member)));
        }
        script + "(assert (distinct a b c))"
    };
    // `(g m)` is `m` for every member, so `(g a)` is not `b`.
    let fixed = applied("(= (g M) M)");
    check(&fixed, &THREE, &[(0, "b", &["b"])], &[false]);
    check(&fixed, &THREE, &[(0, "b", &["a", "b"])], &[true]);
    // `(g m)` is not `m` for any member, so `a` is no member to spend on `(g a)`.
    let moved = applied("(not (= (g M) M))");
    check(&moved, &THREE, &[(0, "a", &["a"])], &[false]);
    check(&moved, &THREE, &[(0, "b", &["a", "b"])], &[true]);
}

fn script_range(script: &mut String, candidate: &str, members: &[&str]) {
    script.push_str("(assert (or");
    for member in members {
        script.push_str(&format!(" (= {candidate} {member})"));
    }
    script.push_str("))");
}

#[test]
fn a_clause_names_only_members_of_its_own_orbit_and_only_its_candidate() {
    let mut script = "(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-const c U)\
        (declare-const d U)(declare-const e U)(declare-const f U)(declare-const x U)\
        (declare-const y U)"
        .to_string();
    script_range(&mut script, "x", &["a", "b", "c"]);
    script_range(&mut script, "y", &["d", "e", "f"]);
    let (session, snapshot) = captured(&script);
    let [a, b, c, d, e, f, x, y] =
        ["a", "b", "c", "d", "e", "f", "x", "y"].map(|name| constant(&session, &snapshot, name));
    let first = Attempt {
        range: 0,
        orbit: vec![a, b, c],
        starts_block: true,
        position: 0,
        candidate: x,
        fresh: a,
        clause: vec![(x, a)],
        relation: Operator::Equal,
    };
    // A clause atom is an equality.
    for (relation, expected) in [(Operator::Equal, true), (Operator::Distinct, false)] {
        let outcome = last_outcome(
            &snapshot,
            &[Attempt {
                relation,
                ..first.clone()
            }],
        );
        assert_eq!(
            matches!(outcome, CertificateOutcome::Accepted(_)),
            expected,
            "{relation:?}: {outcome:?}"
        );
    }
    let second = |clause: &[(Term, Term)]| {
        let outcome = last_outcome(
            &snapshot,
            &[
                first.clone(),
                Attempt {
                    range: 1,
                    orbit: vec![d, e, f],
                    starts_block: true,
                    position: 0,
                    candidate: y,
                    fresh: d,
                    clause: clause.to_vec(),
                    relation: Operator::Equal,
                },
            ],
        );
        matches!(outcome, CertificateOutcome::Accepted(_))
    };
    assert!(second(&[(y, d)]));
    assert!(second(&[(y, d), (y, e)]));
    // A member of the retired orbit, before or after the fresh member.
    assert!(!second(&[(y, a), (y, d)]));
    assert!(!second(&[(y, d), (y, a)]));
    assert!(!second(&[(y, d), (y, b)]));
    // An equality of another term, or with its sides exchanged.
    assert!(!second(&[(x, d)]));
    assert!(!second(&[(y, d), (x, e)]));
    assert!(!second(&[(d, y)]));
    // In the first block, a member of the orbit not yet opened.
    let within = |clause: &[(Term, Term)]| {
        let outcome = last_outcome(
            &snapshot,
            &[Attempt {
                clause: clause.to_vec(),
                ..first.clone()
            }],
        );
        matches!(outcome, CertificateOutcome::Accepted(_))
    };
    assert!(within(&[(x, a), (x, b)]));
    assert!(!within(&[(x, a), (x, d)]));
    assert!(!within(&[(x, a), (x, b), (x, c)]));
}

/// The ground terms of the uninterpreted sort of a query with constants and unary applications.
struct Universe {
    terms: Vec<Term>,
    index: HashMap<Term, usize>,
    /// The declaration and argument of each application.
    application: Vec<Option<(usize, usize)>>,
}

impl Universe {
    fn new(snapshot: &QuerySnapshot, sort: Sort) -> Self {
        let asserted = snapshot
            .assertions()
            .iter()
            .map(|assertion| assertion.term)
            .collect::<Vec<_>>();
        let mut terms = reachable(snapshot, &asserted);
        terms.retain(|&term| snapshot.term(term).unwrap().sort == sort);
        let index = terms
            .iter()
            .enumerate()
            .map(|(index, &term)| (term, index))
            .collect::<HashMap<_, _>>();
        let application = terms
            .iter()
            .map(|&term| {
                let data = snapshot.term(term).unwrap();
                let Operator::Apply(declaration) = data.operator else {
                    panic!("{:?}", data.operator);
                };
                match data.arguments[..] {
                    [] => None,
                    [argument] => Some((declaration.index(), index[&argument])),
                    _ => panic!("an application of several arguments"),
                }
            })
            .collect();
        Universe {
            terms,
            index,
            application,
        }
    }

    /// The class of each term in every partition that an interpretation induces: equal
    /// arguments give equal applications.
    fn partitions(&self) -> Vec<Vec<usize>> {
        let mut partitions = Vec::new();
        self.extend(&mut Vec::new(), &mut partitions);
        partitions
    }

    fn extend(&self, classes: &mut Vec<usize>, partitions: &mut Vec<Vec<usize>>) {
        let count = self.application.len();
        if classes.len() == count {
            let congruent = (0..count).all(|left| {
                (0..left).all(
                    |right| match (self.application[left], self.application[right]) {
                        (Some((f, x)), Some((g, y))) if f == g && classes[x] == classes[y] => {
                            classes[left] == classes[right]
                        }
                        _ => true,
                    },
                )
            });
            if congruent {
                partitions.push(classes.clone());
            }
            return;
        }
        let fresh = classes.iter().max().map_or(0, |&class| class + 1);
        for class in 0..=fresh {
            classes.push(class);
            self.extend(classes, partitions);
            classes.pop();
        }
    }
}

fn holds(snapshot: &QuerySnapshot, universe: &Universe, classes: &[usize], term: Term) -> bool {
    let data = snapshot.term(term).unwrap();
    let boolean = |argument: Term| snapshot.term(argument).unwrap().sort == snapshot.bool_sort();
    let value = |argument: Term| match boolean(argument) {
        true => usize::from(holds(snapshot, universe, classes, argument)),
        false => classes[universe.index[&argument]],
    };
    let values = data.arguments.iter().map(|&argument| value(argument));
    match data.operator {
        Operator::BoolConst(constant) => constant,
        Operator::Not => values.clone().all(|value| value == 0),
        Operator::And => values.clone().all(|value| value == 1),
        Operator::Or => values.clone().any(|value| value == 1),
        Operator::Equal => {
            let values = values.collect::<Vec<_>>();
            values[0] == values[1]
        }
        Operator::Distinct => {
            let values = values.collect::<Vec<_>>();
            (0..values.len()).all(|left| (0..left).all(|right| values[left] != values[right]))
        }
        operator => panic!("{operator:?}"),
    }
}

#[test]
fn partitions_are_counted_by_the_bell_numbers_and_respect_applications() {
    let mut script = "(declare-sort U 0)(declare-fun g (U) U)".to_string();
    for (count, bell) in [(1, 1), (2, 2), (3, 5), (4, 15), (5, 52), (6, 203)] {
        script.push_str(&format!(
            "(declare-const k{count} U)(assert (= k{count} k{count}))"
        ));
        let (session, snapshot) = captured(&script);
        let sort = snapshot
            .term(constant(&session, &snapshot, "k1"))
            .unwrap()
            .sort;
        assert_eq!(Universe::new(&snapshot, sort).partitions().len(), bell);
    }
    // `a`, `b`, `(g a)`, `(g b)`: of the 15 partitions, 5 put `a` with `b`, and 2 of those
    // keep `(g a)` with `(g b)`.
    let (session, snapshot) = captured(
        "(declare-sort U 0)(declare-fun g (U) U)(declare-const a U)(declare-const b U)\
         (assert (= (g a) (g b)))",
    );
    let sort = snapshot
        .term(constant(&session, &snapshot, "a"))
        .unwrap()
        .sort;
    let universe = Universe::new(&snapshot, sort);
    let partitions = universe.partitions();
    assert_eq!(partitions.len(), 12);
    let root = snapshot.assertions()[0].term;
    assert_eq!(
        partitions
            .iter()
            .filter(|classes| holds(&snapshot, &universe, classes, root))
            .count(),
        5
    );
}

struct Problem {
    script: String,
    orbits: Vec<Vec<&'static str>>,
    /// The leading assertions are ranges; each entry is the orbit of one.
    ranges: Vec<usize>,
}

/// Two orbits with a candidate each and constraints closed under the permutations of both.
fn two_orbit_problem(rng: &mut Random) -> Problem {
    let orbits = vec![vec!["a", "b", "c"], vec!["p", "q", "r"]];
    let mut script = "(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-const c U)\
        (declare-const p U)(declare-const q U)(declare-const r U)(declare-const x U)\
        (declare-const u U)"
        .to_string();
    for (candidate, orbit) in [("x", &orbits[0]), ("u", &orbits[1])] {
        script.push_str(&format!(
            "(assert (or (= {candidate} {}) (= {candidate} {}) (= {} {candidate})))",
            orbit[0], orbit[1], orbit[2]
        ));
    }
    let constraints = [
        "(not (= x u))",
        "(= x u)",
        "(distinct a b c)",
        "(distinct p q r)",
        "(not (= M P))",
        "(or (not (= x M)) (not (= u P)))",
        "(or (not (= x M)) (= u P) (not (= M P)))",
        "(= x a)",
        "(= u q)",
        "(or (= x a) (= u p))",
        "(= a p)",
    ];
    for _ in 0..1 + rng.below(3) {
        // The last four constraints are fixed by no permutation of an orbit.
        let template = match rng.chance(88) {
            true => constraints[rng.below(7)],
            false => constraints[7 + rng.below(4)],
        };
        let mut instances = Vec::new();
        for first in &orbits[0] {
            for second in &orbits[1] {
                instances.push(template.replace('M', first).replace('P', second));
            }
        }
        instances.sort();
        instances.dedup();
        for instance in instances {
            script.push_str(&format!("(assert {instance})"));
        }
    }
    Problem {
        script,
        orbits,
        ranges: vec![0, 1],
    }
}

/// Ranges over an orbit and constraints closed under every permutation of its members, and now
/// and then one constraint that is not.
fn restriction_problem(rng: &mut Random) -> Problem {
    if rng.chance(25) {
        return two_orbit_problem(rng);
    }
    let applied = rng.chance(50);
    let members = match applied || rng.chance(30) {
        true => vec!["a", "b", "c"],
        false => vec!["a", "b", "c", "d"],
    };
    let mut script = "(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-const c U)\
        (declare-const d U)(declare-const x U)(declare-const y U)(declare-const z U)\
        (declare-fun g (U) U)"
        .to_string();
    let mut candidates = vec!["x".to_string()];
    if rng.chance(70) {
        candidates.push("y".to_string());
    }
    if applied && rng.chance(70) {
        candidates.extend(members.iter().map(|member| format!("(g {member})")));
    } else if !applied && rng.chance(60) {
        candidates.push("z".to_string());
    }
    let mut ranges = 0;
    for candidate in &candidates {
        // Now and then `x` is one of every two members: each such assertion is a range.
        if candidate == "x" && rng.chance(25) {
            for (index, first) in members.iter().enumerate() {
                for second in &members[index + 1..] {
                    script.push_str(&format!("(assert (or (= x {first}) (= x {second})))"));
                    ranges += 1;
                }
            }
            continue;
        }
        script.push_str(&format!("(assert (or (= {candidate} {})", members[0]));
        for member in &members[1..] {
            script.push_str(&match rng.below(3) {
                0 => format!(" (= {member} {candidate})"),
                1 => format!(" (not (not (= {candidate} {member})))"),
                _ => format!(" (= {candidate} {member})"),
            });
        }
        script.push_str(if rng.chance(20) { " false))" } else { "))" });
        ranges += 1;
    }
    let symmetric: &[&str] = match applied {
        true => &[
            "(not (= x y))",
            "(= x y)",
            "(= (g M) M)",
            "(not (= (g M) M))",
            "(or (= (g M) M) (not (= x M)))",
            "(or (not (= x M)) (not (= y (g M))))",
            "(or (not (= x M)) (= y (g M)))",
            "(not (= (g M) (g N)))",
            "(or (not (= (g M) N)) (not (= x M)))",
            "(or (not (= x M)) (not (= y M)))",
            "(distinct a b c)",
        ],
        false => &[
            "(not (= x y))",
            "(= x y)",
            "(distinct x y z)",
            "(= y z)",
            "(or (= x y) (not (= y z)))",
            "(or (not (= x M)) (not (= y M)))",
            "(or (not (= x M)) (= y M))",
            "(or (not (= x M)) (not (= y N)))",
            "(or (not (= z M)) (= x N) (= y N))",
            "(or (not (= x M)) (not (= z M)) (= y M))",
        ],
    };
    let asymmetric: &[&str] = match applied {
        true => &["(= (g a) b)", "(= x a)", "(not (= (g b) b))", "(= y (g c))"],
        false => &[
            "(= x a)",
            "(not (= y b))",
            "(or (= x a) (= y c))",
            "(or (= y a) (= z b))",
        ],
    };
    let mut templates = (0..1 + rng.below(4))
        .map(|_| symmetric[rng.below(symmetric.len())])
        .collect::<Vec<_>>();
    if rng.chance(15) {
        templates.push(asymmetric[rng.below(asymmetric.len())]);
    }
    if !applied && members.len() == 4 && rng.chance(40) {
        templates.push("(distinct a b c d)");
    }
    for template in templates {
        let mut instances = Vec::new();
        for first in &members {
            for second in &members {
                if first != second || !template.contains('N') {
                    instances.push(template.replace('M', first).replace('N', second));
                }
            }
        }
        instances.sort();
        instances.dedup();
        for instance in instances {
            script.push_str(&match rng.below(10) {
                0 => format!("(assert (not (not {instance})))"),
                1 => format!("(assert (and true {instance}))"),
                2 => format!("(assert (or {instance} false))"),
                _ => format!("(assert {instance})"),
            });
        }
    }
    Problem {
        script,
        orbits: vec![members],
        ranges: vec![0; ranges],
    }
}

const RESTRICTION_SEED: u64 = 0x0844_5eed;
const RESTRICTION_PROBLEMS: usize = 600;
const RESTRICTION_ATTEMPTS: usize = 10;

/// Random restrictions, well-formed and not, over random queries: whenever the checker accepts
/// one, some interpretation of the query still satisfies every accepted clause.
#[test]
fn accepted_restrictions_keep_a_satisfiable_query_satisfiable() {
    let mut rng = Random(RESTRICTION_SEED);
    let (mut sound, mut wide, mut later_blocks, mut refused, mut vacuous) = (0, 0, 0, 0, 0);
    for problem in 0..RESTRICTION_PROBLEMS {
        let Problem {
            script,
            orbits,
            ranges,
        } = restriction_problem(&mut rng);
        let (session, snapshot) = captured(&script);
        let orbits = orbits
            .iter()
            .map(|orbit| {
                orbit
                    .iter()
                    .map(|name| constant(&session, &snapshot, name))
                    .collect::<Vec<_>>()
            })
            .collect::<Vec<_>>();
        let members = orbits.concat();
        let universe = Universe::new(&snapshot, snapshot.term(members[0]).unwrap().sort);
        let mut models = universe.partitions();
        models.retain(|classes| {
            snapshot
                .assertions()
                .iter()
                .all(|assertion| holds(&snapshot, &universe, classes, assertion.term))
        });
        let satisfiable = !models.is_empty();
        let constants = universe
            .terms
            .iter()
            .copied()
            .filter(|term| !members.contains(term))
            .collect::<Vec<_>>();
        let mut accepted = Vec::<Attempt>::new();
        let mut active: Option<(Vec<Term>, u32)> = None;
        // The members that the accepted clauses name.
        let mut locked = Vec::<Term>::new();
        for _ in 0..RESTRICTION_ATTEMPTS {
            let range = rng.below(ranges.len());
            let (orbit, starts_block, position) = match &active {
                Some((orbit, next)) if rng.chance(65) => (orbit.clone(), false, *next),
                _ => {
                    // Mostly the orbit of the range.
                    let mut orbit = match rng.chance(85) {
                        true => orbits[ranges[range]].clone(),
                        false => orbits[rng.below(orbits.len())].clone(),
                    };
                    match rng.below(10) {
                        0 => orbit.reverse(),
                        1 => orbit.rotate_left(1),
                        2 => drop(orbit.remove(rng.below(orbit.len()))),
                        3 => orbit.retain(|member| !locked.contains(member)),
                        4 => orbit = members.clone(),
                        _ => {}
                    }
                    if orbit.len() < 2 {
                        orbit = orbits[ranges[range]].clone();
                    }
                    (orbit, true, 0)
                }
            };
            let candidate = range_candidate(&snapshot, range, &members);
            // Half of the attempts keep the members a restriction has to name.
            let needed = match rng.chance(50) {
                true => reachable(&snapshot, &[candidate])
                    .into_iter()
                    .chain(locked.iter().copied())
                    .filter(|term| orbit.contains(term))
                    .collect::<Vec<_>>(),
                false => Vec::new(),
            };
            let spare = orbit
                .iter()
                .copied()
                .filter(|member| !needed.contains(member))
                .collect::<Vec<_>>();
            let fresh = match (rng.chance(95), spare.is_empty()) {
                (true, false) => spare[rng.below(spare.len())],
                (true, true) => orbit[rng.below(orbit.len())],
                (false, _) => constants[rng.below(constants.len())],
            };
            let mut named = orbit
                .iter()
                .copied()
                .filter(|&member| member == fresh || needed.contains(&member) || rng.chance(25))
                .collect::<Vec<_>>();
            match rng.below(30) {
                0 | 1 if !named.is_empty() => named.rotate_left(1),
                2 => named.push(constants[rng.below(constants.len())]),
                3 => named.retain(|&member| member != fresh),
                4 => named.extend(named.first().copied()),
                5 => named.push(members[rng.below(members.len())]),
                _ => {}
            }
            let mut clause = named
                .iter()
                .map(|&member| (candidate, member))
                .collect::<Vec<_>>();
            if rng.chance(3) && !clause.is_empty() {
                clause[0].0 = constants[rng.below(constants.len())];
            }
            let mut trial = accepted.clone();
            trial.push(Attempt {
                range,
                orbit: orbit.clone(),
                starts_block,
                position,
                candidate,
                fresh,
                clause: clause.clone(),
                relation: Operator::Equal,
            });
            if !matches!(
                last_outcome(&snapshot, &trial),
                CertificateOutcome::Accepted(_)
            ) {
                refused += 1;
                continue;
            }
            models.retain(|classes| {
                clause.iter().any(|(left, right)| {
                    classes[universe.index[left]] == classes[universe.index[right]]
                })
            });
            assert!(
                !satisfiable || !models.is_empty(),
                "problem {problem}: the accepted clauses have no model\n{script}\n{trial:?}"
            );
            match satisfiable {
                true => sound += 1,
                false => vacuous += 1,
            }
            wide +=
                usize::from(position == 0 && clause.len() > 1 && constants.contains(&candidate));
            later_blocks += usize::from(starts_block && !accepted.is_empty());
            for &member in named.iter().filter(|member| members.contains(member)) {
                if !locked.contains(&member) {
                    locked.push(member);
                }
            }
            accepted = trial;
            active = Some((orbit, position + 1));
        }
    }
    assert!(
        sound > 400 && wide > 150 && later_blocks > 30 && refused > 3000,
        "{sound} {wide} {later_blocks} {refused} {vacuous}"
    );
}
