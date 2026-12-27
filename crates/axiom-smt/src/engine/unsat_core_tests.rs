use super::*;
use crate::command::{execute, CommandOutcomeKind, CommandRequest};
use crate::query::{CancellationToken, CheckLimits};
use crate::reader::{ReadOutcome, SExpr, SExprKind, SExprReader};
use crate::session::Session;

use super::super::tests::cases;

fn head(form: &SExpr) -> &str {
    match &form.kind {
        SExprKind::List(children) => match &children[0].kind {
            SExprKind::Atom(token) => &token.text,
            _ => "",
        },
        _ => "",
    }
}

fn forms(source: &str) -> Vec<SExpr> {
    let mut reader = SExprReader::new("core.smt2");
    reader.feed(source.as_bytes()).unwrap();
    reader.finish();
    let mut out = Vec::new();
    while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
        out.push(form);
    }
    out
}

fn prepared(source: &str) -> (Session, QuerySnapshot, CheckControl) {
    let mut session = Session::new();
    for form in forms(source) {
        if matches!(head(&form), "get-unsat-core" | "set-option") {
            continue;
        }
        let outcome = execute(&mut session, form, CheckLimits::default()).unwrap();
        if let CommandOutcomeKind::Request(CommandRequest::Check(prepared)) = outcome.kind {
            let (snapshot, control) = prepared.into_ready().unwrap();
            return (session, snapshot, control);
        }
    }
    let (snapshot, control) = session
        .prepare_controlled_query(&[], CheckLimits::default())
        .unwrap()
        .into_ready()
        .unwrap();
    (session, snapshot, control)
}

fn named(snapshot: &QuerySnapshot) -> Vec<AssertionId> {
    snapshot
        .assertions()
        .iter()
        .filter(|a| a.original_name.is_some())
        .map(|a| a.id)
        .collect()
}

fn subset_source(source: &str, snapshot: &QuerySnapshot, core: &[AssertionId]) -> String {
    let mut out = String::new();
    let mut ordinal = 0;
    for form in forms(source) {
        match head(&form) {
            "get-unsat-core" | "set-option" => continue,
            "assert" => {
                let assertion = &snapshot.assertions()[ordinal];
                ordinal += 1;
                if assertion.original_name.is_some() && !core.contains(&assertion.id) {
                    continue;
                }
            }
            _ => {}
        }
        out.push_str(&source[form.span.start..form.span.end]);
        out.push('\n');
    }
    out
}

fn checked_subset(source: &str, snapshot: &QuerySnapshot, core: &[AssertionId]) -> bool {
    let reduced = subset_source(source, snapshot, core);
    let (_session, reduced, control) = prepared(&reduced);
    let (answer, evidence) = solve_checked(&reduced, &control, &mut EngineStats::default());
    matches!(answer, EngineAnswer::Unsat(_)) && evidence.is_some()
}

fn assert_satisfiable_subset(source: &str, snapshot: &QuerySnapshot, core: &[AssertionId]) {
    let reduced = subset_source(source, snapshot, core);
    let (_session, snapshot, control) = prepared(&reduced);
    let (answer, _) = solve_checked(&snapshot, &control, &mut EngineStats::default());
    assert!(matches!(answer, EngineAnswer::Sat(_)));
}

fn closed_world(encoder: &Encoder<'_, SelectorSink>, core: &[AssertionId]) -> Vec<Lit> {
    encoder
        .solver
        .certificate
        .ordered
        .iter()
        .map(|&(id, selector)| {
            if core.contains(&id) {
                selector
            } else {
                !selector
            }
        })
        .collect()
}

fn assert_core(source: &str, expected: &[&str]) -> EngineStats {
    let (_session, snapshot, control) = prepared(source);
    let names = named(&snapshot);
    let mut stats = EngineStats::default();
    let CoreAnswer::Unsat(core) = extract(&snapshot, &names, &control, &mut stats) else {
        panic!("extraction did not return unsat: {source}");
    };
    let actual: Vec<_> = core
        .iter()
        .map(|id| {
            snapshot
                .assertions()
                .iter()
                .find(|a| a.id == *id)
                .unwrap()
                .original_name
                .as_deref()
                .unwrap()
        })
        .collect();
    assert_eq!(actual, expected);
    assert!(checked_subset(source, &snapshot, &core));
    let dag = Dag::build(&snapshot, &control).unwrap();
    let mut encoder = prepare(&snapshot, &dag, &names, &control).unwrap();
    encoder.assert_implied_equalities().unwrap();
    let all: Vec<_> = encoder
        .solver
        .certificate
        .ordered
        .iter()
        .map(|&(_, s)| s)
        .collect();
    let CoreAnswer::Unsat(same_core) = search(&snapshot, &mut encoder, &control, &all) else {
        panic!("same-engine first solve failed");
    };
    assert_eq!(same_core, core);
    let assumptions = closed_world(&encoder, &core);
    assert!(matches!(
        search(&snapshot, &mut encoder, &control, &assumptions),
        CoreAnswer::Unsat(_)
    ));
    stats
}

const BASIC: &str = "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)
    (assert (=> p q))(assert (! p :named first))
    (assert (! (not q) :named second))(assert (! true :named irrelevant))(check-sat)";

#[test]
fn relaxing_independent_bounds_leaves_a_satisfiable_subset() {
    let source = "(set-logic QF_UF)(declare-sort A 0)
        (declare-const a A)(declare-const b A)(declare-const c A)(declare-const d A)
        (declare-const p A)(declare-const q A)
        (assert (distinct a b c d))
        (assert (! (= p a) :named pa))(assert (! (= p b) :named pb))
        (assert (! (= q c) :named qc))(assert (! (= q d) :named qd))
        (assert (! (distinct a b) :named harmless))(check-sat)";
    let (_session, snapshot, control) = prepared(source);
    let mut keep = named(&snapshot);
    let relaxed = relax_ranges(&snapshot, &keep, &control).unwrap().unwrap();
    keep.retain(|id| !relaxed.contains(id));
    assert_eq!(keep.len(), 3);
    assert_satisfiable_subset(source, &snapshot, &keep);
    for id in relaxed {
        keep.push(id);
        assert!(checked_subset(source, &snapshot, &keep));
        keep.pop();
    }
}

#[test]
fn necessary_names_and_unnamed_background() {
    assert_core(BASIC, &["first", "second"]);
}

#[test]
fn unnamed_contradiction_has_empty_core() {
    assert_core(
        "(set-logic QF_UF)(declare-const p Bool)(assert p)(assert (not p))
        (assert (! true :named unused))(check-sat)",
        &[],
    );
}

#[test]
fn equal_formulas_keep_distinct_occurrences() {
    let source = "(set-logic QF_UF)(declare-const p Bool)
        (assert (! p :named original))(assert (! p :named duplicate))
        (assert (! (not p) :named opposite))(check-sat)";
    assert_core(source, &["original", "opposite"]);
    let (_session, snapshot, control) = prepared(source);
    let dag = Dag::build(&snapshot, &control).unwrap();
    let mut encoder = prepare(&snapshot, &dag, &named(&snapshot), &control).unwrap();
    assert_eq!(encoder.solver.certificate.ordered.len(), 3);
    assert_ne!(
        encoder.solver.certificate.ordered[0].1,
        encoder.solver.certificate.ordered[1].1
    );
    let core = [snapshot.assertions()[1].id, snapshot.assertions()[2].id];
    let assumptions = closed_world(&encoder, &core);
    assert!(matches!(
        search(&snapshot, &mut encoder, &control, &assumptions),
        CoreAnswer::Unsat(_)
    ));
    assert!(checked_subset(source, &snapshot, &core));
}

#[test]
fn omitted_selectors_are_false_and_false_core_is_rejected() {
    let source = "(set-logic QF_UF)(declare-const p Bool)
        (assert (! p :named kept))(assert (! (not p) :named omitted))(check-sat)";
    let (_session, snapshot, control) = prepared(source);
    let dag = Dag::build(&snapshot, &control).unwrap();
    let mut encoder = prepare(&snapshot, &dag, &named(&snapshot), &control).unwrap();
    let kept = [snapshot.assertions()[0].id];
    let assumptions = closed_world(&encoder, &kept);
    assert_eq!(
        assumptions,
        vec![
            encoder.solver.certificate.ordered[0].1,
            !encoder.solver.certificate.ordered[1].1
        ]
    );
    assert_eq!(
        search(&snapshot, &mut encoder, &control, &assumptions),
        CoreAnswer::Sat
    );
    assert!(!checked_subset(source, &snapshot, &kept));
    assert_satisfiable_subset(source, &snapshot, &kept);
    let free = [encoder.solver.certificate.ordered[0].1];
    assert_eq!(
        search(&snapshot, &mut encoder, &control, &free),
        CoreAnswer::Sat
    );
    // Free and false omitted selectors have the same satisfiability; true selectors retain their assertions.
    let all = encoder
        .solver
        .certificate
        .ordered
        .iter()
        .map(|&(_, s)| s)
        .collect::<Vec<_>>();
    assert_eq!(
        search(&snapshot, &mut encoder, &control, &all),
        CoreAnswer::Unsat(vec![
            snapshot.assertions()[0].id,
            snapshot.assertions()[1].id
        ])
    );
}

const SYMMETRY: &str = "(set-logic QF_UF)(declare-sort U 0)
    (declare-const a U)(declare-const b U)(declare-const c U)(declare-const x U)
    (assert (! (distinct a b c) :named n1))
    (assert (! (or (= x a) (= x b) (= x c)) :named n2))
    (assert (! (not (= x a)) :named n3))
    (assert (! (not (= x b)) :named n4))
    (assert (! (not (= x c)) :named n5))(check-sat)";

#[test]
fn symmetry_is_absent_from_core_mode() {
    let source = "(set-logic QF_UF)
        (declare-sort U 0)(declare-const a U)(declare-const b U)
        (declare-const x U)(declare-const y U)(declare-const z U)
        (declare-const p Bool)(assert p)
        (assert (or (= x a) (= x b)))
        (assert (or (= y a) (= y b)))
        (assert (or (= z a) (= z b)))
        (assert (not (= x y)))(assert (not (= y z)))(assert (not (= x z)))
        (check-sat)";
    let source = name_all(source);
    let (_session, snapshot, control) = prepared(&source);
    let mut ordinary = EngineStats::default();
    assert!(matches!(
        crate::engine::encode::solve_checked(&snapshot, &control, &mut ordinary).0,
        EngineAnswer::Unsat(_)
    ));
    assert!(ordinary.symmetry_clauses > 0);
    let mut stats = EngineStats::default();
    let CoreAnswer::Unsat(core) = extract(&snapshot, &named(&snapshot), &control, &mut stats)
    else {
        panic!("core mode did not return unsat");
    };
    assert_eq!(stats.symmetry_clauses, 0);
    let expected: Vec<_> = snapshot.assertions()[1..].iter().map(|a| a.id).collect();
    assert_eq!(core, expected);
    assert!(checked_subset(&source, &snapshot, &core));
    let dag = Dag::build(&snapshot, &control).unwrap();
    let mut encoder = prepare(&snapshot, &dag, &named(&snapshot), &control).unwrap();
    let assumptions = closed_world(&encoder, &core);
    assert!(matches!(
        search(&snapshot, &mut encoder, &control, &assumptions),
        CoreAnswer::Unsat(_)
    ));
}

#[test]
fn checked_subset_rejects_unguarded_symmetry_core() {
    assert_core(SYMMETRY, &["n2", "n3", "n4", "n5"]);
    let (_session, snapshot, control) = prepared(SYMMETRY);
    let dag = Dag::build(&snapshot, &control).unwrap();
    let mut encoder = prepare(&snapshot, &dag, &named(&snapshot), &control).unwrap();
    let equality = snapshot.term_table().args(dag.assertions[2])[0];
    let lit = encoder.lit(equality);
    let local = encoder.local_artifact;
    encoder
        .solver
        .add_clause_with_artifact(&[lit], local)
        .unwrap();
    let all: Vec<_> = encoder
        .solver
        .certificate
        .ordered
        .iter()
        .map(|&(_, s)| s)
        .collect();
    let CoreAnswer::Unsat(core) = search(&snapshot, &mut encoder, &control, &all) else {
        panic!("inserted restriction did not cause unsat");
    };
    assert_eq!(core, vec![snapshot.assertions()[2].id]);
    assert!(!checked_subset(SYMMETRY, &snapshot, &core));
    assert_satisfiable_subset(SYMMETRY, &snapshot, &core);
}

#[test]
fn equality_learning_keeps_source_guard() {
    let source = "(set-logic QF_UF)(declare-sort U 0)
        (declare-const a U)(declare-const b U)(declare-const c U)(declare-const d U)
        (assert (! (or (and (= a c) (= c b)) (and (= a d) (= d b))) :named diamond))
        (assert (! (not (= a b)) :named opposite))(assert (! true :named irrelevant))(check-sat)";
    let stats = assert_core(source, &["diamond", "opposite"]);
    assert!(stats.learned_equalities > 0);
}

#[test]
fn invalid_name_sets_and_assumptions_are_unknown() {
    let (_session, snapshot, control) = prepared(BASIC);
    let mut ids = named(&snapshot);
    ids.push(ids[0]);
    assert_eq!(
        extract(&snapshot, &ids, &control, &mut EngineStats::default()),
        CoreAnswer::Unknown
    );
    let ids = vec![snapshot.assertions()[0].id];
    assert_eq!(
        extract(&snapshot, &ids, &control, &mut EngineStats::default()),
        CoreAnswer::Unknown
    );
    let (_other, alien, _) = prepared(BASIC);
    let ids = named(&alien);
    assert_eq!(
        extract(&snapshot, &ids, &control, &mut EngineStats::default()),
        CoreAnswer::Unknown
    );
    let source = "(set-logic QF_UF)(declare-const p Bool)(assert (! p :named a))(check-sat-assuming ((not p)))";
    let (_session, snapshot, control) = prepared(source);
    assert_eq!(
        extract(
            &snapshot,
            &named(&snapshot),
            &control,
            &mut EngineStats::default()
        ),
        CoreAnswer::Unknown
    );
}

#[test]
fn theory_and_learned_clauses_survive_database_reduction() {
    let holes = 7;
    let pigeons = holes + 1;
    let mut source = String::from("(set-logic QF_UF)(declare-sort U 0)");
    for i in 0..holes {
        source.push_str(&format!("(declare-const h{i} U)"));
    }
    for i in 0..pigeons {
        source.push_str(&format!("(declare-const p{i} U)"));
    }
    let mut expected = Vec::new();
    for i in 0..pigeons {
        let name = format!("range_{i}");
        expected.push(name.clone());
        source.push_str("(assert (! (or");
        for j in 0..holes {
            source.push_str(&format!(" (= p{i} h{j})"));
        }
        source.push_str(&format!(") :named {name}))"));
    }
    for i in 0..pigeons {
        for j in i + 1..pigeons {
            let name = format!("different_{i}_{j}");
            expected.push(name.clone());
            source.push_str(&format!("(assert (! (not (= p{i} p{j})) :named {name}))"));
        }
    }
    source.push_str("(assert (! true :named irrelevant))(check-sat)");
    let expected: Vec<_> = expected.iter().map(String::as_str).collect();
    // Removing any range frees one pigeon; removing any disequality lets that pair share a hole.
    let stats = assert_core(&source, &expected);
    // The callback counter tracks late registration; fresh EUF evidence is conflicts and explanations.
    assert!(stats.sat.theory_conflicts > 0, "{:?}", stats.sat);
    assert!(stats.sat.explanations > 0, "{:?}", stats.sat);
    assert!(stats.sat.learned_clauses > 0, "{:?}", stats.sat);
    assert!(stats.sat.reductions > 0, "{:?}", stats.sat);
    let (_session, snapshot, _) = prepared(&source);
    let false_subset: Vec<_> = snapshot.assertions()[1..pigeons + pigeons * (pigeons - 1) / 2]
        .iter()
        .map(|assertion| assertion.id)
        .collect();
    assert!(!checked_subset(&source, &snapshot, &false_subset));
    assert_satisfiable_subset(&source, &snapshot, &false_subset);
    println!("REDUCTION_STATS {:?}", stats.sat);
}

#[test]
fn stopped_solve_has_no_core() {
    let (_session, snapshot, _) = prepared(BASIC);
    let token = CancellationToken::new();
    token.cancel();
    let control = CheckControl::new(&CheckLimits {
        cancellation: Some(token),
        timeout: None,
    });
    assert_eq!(
        extract(
            &snapshot,
            &named(&snapshot),
            &control,
            &mut EngineStats::default()
        ),
        CoreAnswer::Stopped(StopReason::Cancelled)
    );
}

#[test]
fn sat_has_no_core() {
    let (_session, snapshot, control) =
        prepared("(set-logic QF_UF)(declare-const p Bool)(assert (! p :named a))(check-sat)");
    assert_eq!(
        extract(
            &snapshot,
            &named(&snapshot),
            &control,
            &mut EngineStats::default()
        ),
        CoreAnswer::Sat
    );
}

fn name_all(source: &str) -> String {
    let mut out = String::new();
    let mut ordinal = 0;
    for form in forms(source) {
        let text = &source[form.span.start..form.span.end];
        if head(&form) == "assert" {
            let SExprKind::List(children) = &form.kind else {
                unreachable!()
            };
            let formula = &source[children[1].span.start..children[1].span.end];
            if head(&children[1]) == "!" {
                out.push_str(text);
                out.push('\n');
            } else {
                let mut name = format!("core_assertion_{ordinal}");
                while source.contains(&name) {
                    name.push('_');
                }
                out.push_str(&format!("(assert (! {formula} :named {name}))\n"));
            }
            ordinal += 1;
        } else {
            out.push_str(text);
            out.push('\n');
        }
    }
    out
}

#[test]
fn corpus_statuses_match_and_all_returned_cores_are_checked() {
    let mut plain = 0;
    let mut refused = 0;
    for &(label, source, expected) in cases::CASES.iter().chain(cases::SYMMETRY_CASES) {
        let checks = forms(source)
            .iter()
            .filter(|form| matches!(head(form), "check-sat" | "check-sat-assuming"))
            .count();
        let source = name_all(source);
        assert_eq!(
            forms(&source)
                .iter()
                .filter(|form| matches!(head(form), "check-sat" | "check-sat-assuming"))
                .count(),
            checks,
            "{label}: original queries are preserved"
        );
        let (_session, snapshot, control) = prepared(&source);
        let ordinary = solve(&snapshot, &control, &mut EngineStats::default());
        let actual = extract(
            &snapshot,
            &named(&snapshot),
            &control,
            &mut EngineStats::default(),
        );
        let temporary_assumptions = match label {
            "symmetry-multistep-duplicates-assumptions" => Some(2),
            "symmetry-pigeonhole" => Some(1),
            _ => None,
        };
        if let Some(count) = temporary_assumptions {
            assert_eq!(snapshot.assumptions().len(), count, "{label}");
            assert_eq!(
                actual,
                CoreAnswer::Unknown,
                "{label}: temporary assumptions refuse extraction without a core"
            );
            match expected {
                "sat" => assert!(matches!(ordinary, EngineAnswer::Sat(_)), "{label}"),
                "unsat" => assert!(matches!(ordinary, EngineAnswer::Unsat(_)), "{label}"),
                other => panic!("{label}: unexpected status {other}"),
            }
            refused += 1;
            continue;
        }
        assert!(snapshot.assumptions().is_empty(), "{label}");
        match actual {
            CoreAnswer::Unsat(core) => {
                assert!(matches!(ordinary, EngineAnswer::Unsat(_)), "{label}");
                assert_eq!(expected, "unsat", "{label}");
                assert!(checked_subset(&source, &snapshot, &core), "{label}");
                let dag = Dag::build(&snapshot, &control).unwrap();
                let mut encoder = prepare(&snapshot, &dag, &named(&snapshot), &control).unwrap();
                encoder.assert_implied_equalities().unwrap();
                let all: Vec<_> = encoder
                    .solver
                    .certificate
                    .ordered
                    .iter()
                    .map(|&(_, selector)| selector)
                    .collect();
                assert_eq!(
                    search(&snapshot, &mut encoder, &control, &all),
                    CoreAnswer::Unsat(core.clone()),
                    "{label}"
                );
                let assumptions = closed_world(&encoder, &core);
                assert!(
                    matches!(
                        search(&snapshot, &mut encoder, &control, &assumptions),
                        CoreAnswer::Unsat(_)
                    ),
                    "{label}"
                );
            }
            CoreAnswer::Sat => {
                assert!(matches!(ordinary, EngineAnswer::Sat(_)), "{label}");
                assert_eq!(expected, "sat", "{label}");
            }
            other => panic!("{label}: {other:?}"),
        }
        plain += 1;
    }
    assert_eq!(plain, 39);
    assert_eq!(refused, 2);
}

fn compare_source(source: &str) {
    let source = name_all(source);
    let (_session, snapshot, control) = prepared(&source);
    let ordinary = solve(&snapshot, &control, &mut EngineStats::default());
    let actual = extract(
        &snapshot,
        &named(&snapshot),
        &control,
        &mut EngineStats::default(),
    );
    match actual {
        CoreAnswer::Sat => assert!(matches!(ordinary, EngineAnswer::Sat(_))),
        CoreAnswer::Unsat(core) => {
            assert!(matches!(ordinary, EngineAnswer::Unsat(_)));
            assert!(checked_subset(&source, &snapshot, &core));
            let dag = Dag::build(&snapshot, &control).unwrap();
            let mut encoder = prepare(&snapshot, &dag, &named(&snapshot), &control).unwrap();
            encoder.assert_implied_equalities().unwrap();
            let all: Vec<_> = encoder
                .solver
                .certificate
                .ordered
                .iter()
                .map(|&(_, s)| s)
                .collect();
            assert_eq!(
                search(&snapshot, &mut encoder, &control, &all),
                CoreAnswer::Unsat(core.clone())
            );
            let assumptions = closed_world(&encoder, &core);
            assert!(matches!(
                search(&snapshot, &mut encoder, &control, &assumptions),
                CoreAnswer::Unsat(_)
            ));
        }
        other => panic!("{other:?}: {source}"),
    }
}

#[test]
fn folded_fixture_statuses_match() {
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"));
    for case in 1..=20 {
        let file = root.join(format!(
            "tests/fixtures/checked-folded-ite/case-{case:02}.smt2"
        ));
        compare_source(&std::fs::read_to_string(file).unwrap());
    }
    compare_source(include_str!(
        "../../tests/fixtures/checked-boolean-equality/folded-false-uf-argument.smt2"
    ));
}

#[test]
fn generated_regression_statuses_match() {
    let mut seed = 22731074u64;
    let mut next = |limit: usize| {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        seed as usize % limit
    };
    for case in 0..128 {
        let mut expressions = ["p", "q", "r", "true", "false"].map(str::to_owned).to_vec();
        if case >= 64 {
            expressions.extend(
                [
                    "(= a b)",
                    "(= (f a) (ite p b a))",
                    "(h a)",
                    "(= (g (not p)) (g q))",
                ]
                .map(str::to_owned),
            );
        }
        for _ in 0..12 {
            let a = expressions[next(expressions.len())].clone();
            let b = expressions[next(expressions.len())].clone();
            let c = expressions[next(expressions.len())].clone();
            expressions.push(match next(8) {
                0 => format!("(not {a})"),
                1 => format!("(and {a} {b} {c})"),
                2 => format!("(or {a} {b} {c})"),
                3 => format!("(=> {a} {b} {c})"),
                4 => format!("(xor {a} {b} {c})"),
                5 => format!("(= {a} {b} {c})"),
                6 => format!("(distinct {a} {b})"),
                _ => format!("(ite {a} {b} {c})"),
            });
        }
        let root = expressions.last().unwrap();
        let source = format!("(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(declare-const r Bool)(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-fun f (U) U)(declare-fun h (U) Bool)(declare-fun g (Bool) U)(assert {root})(check-sat)");
        compare_source(&source);
    }
}

#[path = "unsat_core_driver.rs"]
mod driver;

#[path = "unsat_core_guard_tests.rs"]
mod guard_checks;

#[path = "unsat_core_pass_limits_tests.rs"]
mod pass_limits_tests;
#[path = "unsat_core_selfcheck_tests.rs"]
mod selfcheck_tests;
#[path = "unsat_core_shrink_tests.rs"]
mod shrink_tests;
