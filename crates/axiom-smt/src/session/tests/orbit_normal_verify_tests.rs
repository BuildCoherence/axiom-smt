//! The orbit checker against the symmetry producer: every identity of the producer's normal form
//! is an identity of the checker's canonical form, and every restriction the producer emits on
//! folded spellings is accepted.

use std::collections::HashMap;

use super::*;
use crate::certify::{orbit_canonical_forms, TermRef};
use crate::command::{CommandOutcomeKind, CommandRequest};
use crate::engine::encode::solve_with_checked_symmetry;
use crate::engine::normal::tests::{dag_of, Rng};
use crate::engine::normal::{ConeMasks, Normal, Renaming};

/// The public status of every check, and whether each used a checked symmetry clause.
pub(super) fn checked_symmetry_statuses(script: &str) -> Vec<(CheckStatus, bool)> {
    let mut session = Session::new();
    let mut reader = SExprReader::new("folded-symmetry.smt2");
    reader.feed(script.as_bytes()).unwrap();
    reader.finish();
    let mut statuses = Vec::new();
    while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
        let Ok(outcome) = execute(&mut session, form, CheckLimits::default()) else {
            continue;
        };
        if let CommandOutcomeKind::Request(CommandRequest::Check(prepared)) = outcome.kind {
            let tag = prepared.admission.result_tag();
            let (snapshot, control) = prepared.into_ready().unwrap();
            let mut stats = CheckStats::default();
            let answer = solve_with_checked_symmetry(
                &snapshot,
                &control,
                stats.engine.insert(EngineStats::default()),
            );
            let symmetric = stats.engine.as_ref().unwrap().symmetry_clauses > 0;
            let started = Instant::now();
            let decision = Session::propose_engine_decision(snapshot, &control, &mut stats, answer);
            let status = session
                .finalize_decision(tag, Some(&control), stats, started, decision, |_| {})
                .unwrap();
            statuses.push((status, symmetric));
        }
    }
    statuses
}

#[test]
fn checked_symmetry_accepts_every_fold_of_the_producer_normal_form() {
    const PRELUDE: &str = "(declare-sort U 0)(declare-const a U)(declare-const b U)\
        (declare-const x U)(declare-fun p (U) Bool)(declare-fun g (Bool) U)\
        (declare-const q Bool)(declare-const r Bool)(assert (or (= x a) (= x b)))";
    for (body, expected) in [
        (
            "(assert (= (g (p a)) x))(assert (= (g (not (not (p b)))) x))",
            CheckStatus::Sat,
        ),
        (
            "(assert (= (g (p a)) x))(assert (= (g (or (p b) false)) x))",
            CheckStatus::Sat,
        ),
        (
            "(assert (= (g (p a)) x))(assert (= (g (and true (p b))) x))",
            CheckStatus::Sat,
        ),
        (
            "(assert (= (g (p a)) x))(assert (= (g (= (p b) true)) x))",
            CheckStatus::Sat,
        ),
        (
            "(assert (= (g (not (p a))) x))(assert (= (g (= false (p b))) x))",
            CheckStatus::Sat,
        ),
        (
            "(assert (= (g (not (p a))) x))(assert (= (g (distinct (p b) true)) x))",
            CheckStatus::Sat,
        ),
        (
            "(assert (= (g (not (= (p a) q))) x))(assert (= (g (= (not (p b)) q)) x))",
            CheckStatus::Sat,
        ),
        (
            "(assert (= (g (and (p a) (not (p a)))) x))",
            CheckStatus::Sat,
        ),
        (
            "(assert (= (g (or (p a) (not (p a)))) x))",
            CheckStatus::Sat,
        ),
        ("(assert (= (g (= (p a) (not (p a)))) x))", CheckStatus::Sat),
        ("(assert (= (g (distinct (p a) q r)) x))", CheckStatus::Sat),
        ("(assert (p a))(assert (not (not (p b))))", CheckStatus::Sat),
        ("(assert (p a))(assert (= (p b) true))", CheckStatus::Sat),
        ("(assert (p a))(assert (or (p b) false))", CheckStatus::Sat),
        ("(assert (and (p a) q))(assert (p b))", CheckStatus::Sat),
        (
            "(assert (not (or (p a) q)))(assert (not (p b)))",
            CheckStatus::Sat,
        ),
        (
            "(assert (p a))(assert (= (p b) true))(assert (not (p x)))",
            CheckStatus::Unsat,
        ),
        (
            "(assert (not (= (g (p a)) (g (= (p a) true)))))",
            CheckStatus::Unsat,
        ),
        (
            "(assert (= (g (p a)) a))(assert (= (g (or (p b) false)) b))\
             (assert (not (= (g (p x)) x)))",
            CheckStatus::Unsat,
        ),
    ] {
        assert_eq!(
            checked_symmetry_statuses(&format!("{PRELUDE}{body}(check-sat)")),
            [(expected, true)],
            "{body}"
        );
    }
    for (script, checks) in [
        (
            include_str!("../../../tests/fixtures/checked-symmetry-folds/mixed-7602.smt2"),
            4,
        ),
        (
            include_str!("../../../tests/fixtures/checked-symmetry-folds/mixed-7602-original.smt2"),
            4,
        ),
        (
            include_str!("../../../tests/fixtures/checked-symmetry-folds/eq-heavy-7606.smt2"),
            1,
        ),
        (
            include_str!(
                "../../../tests/fixtures/checked-symmetry-folds/eq-heavy-7606-original.smt2"
            ),
            1,
        ),
        (
            include_str!("../../../tests/fixtures/checked-symmetry-folds/medium-7608.smt2"),
            1,
        ),
        (
            include_str!(
                "../../../tests/fixtures/checked-symmetry-folds/medium-7608-original.smt2"
            ),
            1,
        ),
    ] {
        let statuses = checked_symmetry_statuses(script);
        assert_eq!(statuses.len(), checks, "{script}");
        assert!(
            statuses.iter().all(|status| status.0 == CheckStatus::Unsat),
            "{script}: {statuses:?}"
        );
        assert!(statuses.iter().any(|status| status.1), "{script}");
    }
}

/// The folded range and candidate spellings the checker reads on their canonical forms.
#[test]
fn checked_symmetry_accepts_folded_ranges_and_candidates() {
    const PRELUDE: &str = "(declare-sort U 0)(declare-const a U)(declare-const b U)\
        (declare-const c U)(declare-const x U)(declare-fun p (U) Bool)(declare-fun w (Bool) U)\
        (declare-const q Bool)";
    for body in [
        "(assert (or (= x a) (not (not (= x b)))))",
        "(assert (or (= x a) (and true (= x b))))",
        "(assert (or (= x a) (= (= x b) true)))",
        "(assert (or (= x a) (not (distinct x b))))",
        "(assert (or (= x a) (= x b) (and q (not q))))",
        "(assert (or (= (w q) a) (= (w (not (not q))) b)))",
        "(assert (or (= (w (= a a)) a) (= (w (= a a)) b) (= (w (= a a)) c)))",
        "(assert (or (= (w (and (p a) false)) a) (= (w false) b)))",
    ] {
        let statuses = checked_symmetry_statuses(&format!("{PRELUDE}{body}(check-sat)"));
        assert_eq!(statuses, [(CheckStatus::Sat, true)], "{body}");
    }
}

fn orbit_fragment_term(rng: &mut Rng, depth: usize) -> String {
    if depth == 0 || rng.chance(40) {
        return ["c0", "c1", "c2", "x"][rng.below(4)].to_string();
    }
    match rng.below(3) {
        0 => format!(
            "(f {} {})",
            orbit_fragment_term(rng, depth - 1),
            orbit_fragment_term(rng, depth - 1)
        ),
        1 => format!("(g {})", orbit_fragment_term(rng, depth - 1)),
        _ => format!("(k {})", orbit_fragment_formula(rng, depth - 1)),
    }
}

/// Formulas over the operators the checked symmetry path admits.
fn orbit_fragment_formula(rng: &mut Rng, depth: usize) -> String {
    if depth == 0 || rng.chance(30) {
        let shallow = depth.min(1);
        return match rng.below(6) {
            0 => "true".to_string(),
            1 => "false".to_string(),
            2 => "q".to_string(),
            3 => "r".to_string(),
            4 => format!("(P {})", orbit_fragment_term(rng, shallow)),
            _ => format!(
                "(= {} {})",
                orbit_fragment_term(rng, shallow),
                orbit_fragment_term(rng, shallow)
            ),
        };
    }
    let head = rng.below(8);
    let count = 2 + rng.below(if matches!(head, 2 | 3) { 3 } else { 2 });
    match head {
        0 | 1 => format!("(not {})", orbit_fragment_formula(rng, depth - 1)),
        2..=5 => {
            let operands = (0..if head == 4 { 2 } else { count })
                .map(|_| orbit_fragment_formula(rng, depth - 1))
                .collect::<Vec<_>>()
                .join(" ");
            format!("({} {operands})", ["and", "or", "=", "distinct"][head - 2])
        }
        6 => {
            let operands = (0..count)
                .map(|_| orbit_fragment_term(rng, depth - 1))
                .collect::<Vec<_>>()
                .join(" ");
            format!("(distinct {operands})")
        }
        _ => format!("(B {})", orbit_fragment_formula(rng, depth - 1)),
    }
}

const FRAGMENT_PRELUDE: &str = "(declare-sort U 0)(declare-fun c0 () U)(declare-fun c1 () U)\
    (declare-fun c2 () U)(declare-fun x () U)(declare-fun f (U U) U)(declare-fun g (U) U)\
    (declare-fun k (Bool) U)(declare-fun P (U) Bool)(declare-fun B (Bool) Bool)\
    (declare-fun q () Bool)(declare-fun r () Bool)(assert (distinct c0 c1 c2))";

/// Every term of 300 random scripts under each rotation of three members: two terms have one
/// canonical form exactly when the producer gives them one normal form.
#[test]
fn orbit_canonical_forms_identify_exactly_the_producer_normal_forms() {
    let mut rng = Rng::new(0x841);
    let (mut identified, mut terms) = (0, 0);
    for _ in 0..300 {
        let mut script = FRAGMENT_PRELUDE.to_string();
        for _ in 0..10 {
            script.push_str(&format!("(assert {})", orbit_fragment_formula(&mut rng, 3)));
        }
        let dag = dag_of(&script);
        let ids = (0..dag.len() as u32)
            .map(|id| (dag.node(id).term, id))
            .collect::<HashMap<_, _>>();
        let term = |reference| {
            let TermRef::Original(term) = reference else {
                return None;
            };
            let id = *ids.get(&term)?;
            let arguments = dag
                .args(id)
                .iter()
                .map(|&argument| TermRef::Original(dag.node(argument).term))
                .collect();
            Some((dag.node(id).operator, dag.node(id).sort, arguments))
        };
        let mut normal = Normal::build(&dag);
        let constants = dag.args(dag.assertions[0]).to_vec();
        let members = constants
            .iter()
            .map(|&id| TermRef::Original(dag.node(id).term))
            .collect::<Vec<_>>();
        let forms = constants
            .iter()
            .map(|&id| normal.of(id).unwrap())
            .collect::<Vec<_>>();
        let rotations = (0..members.len())
            .map(|rotation| {
                (0..members.len())
                    .map(|index| (index + rotation) % members.len())
                    .collect::<Vec<_>>()
            })
            .collect::<Vec<_>>();
        let images = rotations
            .iter()
            .map(|rotation| rotation.iter().map(|&index| members[index]).collect())
            .collect::<Vec<Vec<_>>>();
        let roots = (0..dag.len() as u32)
            .filter(|&id| normal.of(id).is_some())
            .collect::<Vec<_>>();
        let canonical = orbit_canonical_forms(
            &roots
                .iter()
                .map(|&id| TermRef::Original(dag.node(id).term))
                .collect::<Vec<_>>(),
            &members,
            &images.iter().map(Vec::as_slice).collect::<Vec<_>>(),
            term,
        )
        .unwrap();
        let mut masks = ConeMasks::new();
        let mut renaming = Renaming::new();
        let mut forward = HashMap::new();
        let mut backward = HashMap::new();
        for (rotation, canonical) in rotations.iter().zip(canonical) {
            masks.reset(&forms);
            renaming.reset(
                &rotation
                    .iter()
                    .map(|&index| forms[index])
                    .collect::<Vec<_>>(),
            );
            for (&id, canonical) in roots.iter().zip(canonical) {
                terms += 1;
                let form = normal
                    .subst(
                        normal.of(id).unwrap(),
                        &mut renaming,
                        &mut masks,
                        usize::MAX,
                    )
                    .unwrap();
                if let Some(&previous) = forward.get(&form) {
                    identified += 1;
                    assert_eq!(previous, canonical, "coarseness {script}: node {id}");
                }
                forward.insert(form, canonical);
                assert_eq!(
                    *backward.entry(canonical).or_insert(form),
                    form,
                    "fineness {script}: node {id}"
                );
            }
        }
    }
    assert!(
        identified > 20_000 && terms > 40_000,
        "{identified} {terms}"
    );
}

/// One formula shape drawn from `shape`, with each Boolean subformula in a spelling drawn from
/// `spelling`: equal `shape` states give formulas that differ only by folds.
fn respelled_formula(shape: &mut Rng, spelling: &mut Rng, slots: &[&str], depth: usize) -> String {
    let formula = if depth == 0 || shape.chance(30) {
        match shape.below(5) {
            0 => "q".to_string(),
            1 => "r".to_string(),
            2 | 3 => format!(
                "(P {})",
                respelled_term(shape, spelling, slots, depth.min(1))
            ),
            _ => format!(
                "(= {} {})",
                respelled_term(shape, spelling, slots, depth.min(1)),
                respelled_term(shape, spelling, slots, depth.min(1))
            ),
        }
    } else {
        let head = shape.below(7);
        let count = 2 + shape.below(2);
        match head {
            0 => format!(
                "(not {})",
                respelled_formula(shape, spelling, slots, depth - 1)
            ),
            1..=4 => {
                let operands = (0..if head > 2 { 2 } else { count })
                    .map(|_| respelled_formula(shape, spelling, slots, depth - 1))
                    .collect::<Vec<_>>()
                    .join(" ");
                format!("({} {operands})", ["and", "or", "=", "distinct"][head - 1])
            }
            5 => {
                let operands = (0..count)
                    .map(|_| respelled_term(shape, spelling, slots, depth - 1))
                    .collect::<Vec<_>>()
                    .join(" ");
                format!("(distinct {operands})")
            }
            _ => format!(
                "(B {})",
                respelled_formula(shape, spelling, slots, depth - 1)
            ),
        }
    };
    respelled(spelling, formula)
}

fn respelled_term(shape: &mut Rng, spelling: &mut Rng, slots: &[&str], depth: usize) -> String {
    if depth == 0 || shape.chance(45) {
        return slots[shape.below(slots.len())].to_string();
    }
    match shape.below(3) {
        0 => format!(
            "(f {} {})",
            respelled_term(shape, spelling, slots, depth - 1),
            respelled_term(shape, spelling, slots, depth - 1)
        ),
        1 => format!("(g {})", respelled_term(shape, spelling, slots, depth - 1)),
        _ => format!(
            "(k {})",
            respelled_formula(shape, spelling, slots, depth - 1)
        ),
    }
}

/// A formula equivalent to `formula` in every interpretation.
fn respelled(spelling: &mut Rng, formula: String) -> String {
    if !spelling.chance(35) {
        return formula;
    }
    match spelling.below(12) {
        0 => format!("(not (not {formula}))"),
        1 => format!("(= {formula} true)"),
        2 => format!("(= true {formula})"),
        3 => format!("(not (= {formula} false))"),
        4 => format!("(= (not {formula}) false)"),
        5 => format!("(distinct {formula} false)"),
        6 => format!("(not (distinct true {formula}))"),
        7 => format!("(or {formula} false)"),
        8 => format!("(and true {formula} true)"),
        9 => format!("(or false {formula} (and q (not q)))"),
        10 => format!("(and {formula} (or r (not r)) {formula})"),
        _ => format!("(or {formula} (distinct q r {formula}))"),
    }
}

const SYMMETRIC_SEED: u64 = 0x0841_c0de;
pub(super) const SYMMETRIC_SCRIPTS: usize = 400;

/// Random assertion sets closed under every permutation of three members, each image in its own
/// spelling, with ranges of `x`, `y` and `(g x)` over the members: every check must keep its
/// answer. The images mention `fixed` beside the members. Returns how many checks used a
/// symmetry clause, were satisfiable, and were unsatisfiable.
pub(super) fn respelled_symmetric_checks(seed: u64, fixed: &str) -> (usize, usize, usize) {
    const MEMBERS: [&str; 3] = ["c0", "c1", "c2"];
    let mut rng = Rng::new(seed);
    let (mut symmetric, mut sat, mut unsat) = (0, 0, 0);
    for index in 0..SYMMETRIC_SCRIPTS {
        let mut script = FRAGMENT_PRELUDE.to_string();
        script.push_str("(declare-fun y () U)(declare-fun z () U)");
        let mut spelling = Rng::new(rng.next());
        for candidate in ["x", "y", "(g x)"].into_iter().take(1 + rng.below(3)) {
            let mut leaves = MEMBERS
                .iter()
                .map(|member| {
                    let leaf = if spelling.chance(50) {
                        format!("(= {candidate} {member})")
                    } else {
                        format!("(= {member} {candidate})")
                    };
                    respelled(&mut spelling, leaf)
                })
                .collect::<Vec<_>>();
            if spelling.chance(30) {
                leaves.push("false".to_string());
            }
            script.push_str(&format!("(assert (or {}))", leaves.join(" ")));
        }
        for _ in 0..1 + rng.below(3) {
            let shape = rng.next();
            let mut images = Vec::new();
            for first in MEMBERS {
                for second in MEMBERS.into_iter().filter(|&second| second != first) {
                    images.push(respelled_formula(
                        &mut Rng::new(shape),
                        &mut spelling,
                        &[first, second, fixed],
                        3,
                    ));
                }
            }
            // Some images share one assertion as a conjunction or a negated disjunction.
            while let Some(image) = images.pop() {
                match (spelling.below(4), images.pop()) {
                    (0, Some(other)) => {
                        script.push_str(&format!("(assert (and {image} {other}))"));
                    }
                    (1, Some(other)) => {
                        script.push_str(&format!("(assert (not (or (not {image}) (not {other}))))"))
                    }
                    (_, other) => {
                        script.push_str(&format!("(assert {image})"));
                        images.extend(other);
                    }
                }
            }
        }
        script.push_str("(check-sat)");
        let statuses = checked_symmetry_statuses(&script);
        let [(status, used)] = statuses[..] else {
            panic!("script {index}: {statuses:?}\n{script}");
        };
        match status {
            CheckStatus::Sat => sat += 1,
            CheckStatus::Unsat => unsat += 1,
            _ => panic!("script {index}: {status:?}\n{script}"),
        }
        symmetric += usize::from(used);
    }
    (symmetric, sat, unsat)
}

/// No image mentions a term that has a range, so no restriction clause is already asserted.
#[test]
fn checked_symmetry_accepts_the_producer_restrictions_on_respelled_symmetric_sets() {
    let (symmetric, sat, unsat) = respelled_symmetric_checks(SYMMETRIC_SEED, "z");
    assert!(
        symmetric > SYMMETRIC_SCRIPTS / 2 && sat > 20 && unsat > 20,
        "{symmetric} {sat} {unsat}"
    );
}
