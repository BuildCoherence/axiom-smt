use super::solve::{
    check_refutation, GroundView, LoopBudget, LoopOutcome, LoopUnknown, QuantifiedSolve, Selection,
};
use super::{Formula, Incomplete, Lowering};
use crate::certify::quantified::{
    ClaimNode, FactId, FreshSymbol, InstanceBudget, QuantifiedChecker, QuantifiedRefutation,
    QuantifiedStep, Refusal, StreamOutcome, Verdict,
};
use crate::check_control::{CheckControl, StopReason};
use crate::engine::encode::EngineAnswer;
use crate::query::quantified::smtlib_reader::{read, ReadQuery};
use crate::query::quantified::QuantifiedFixtureBuilder;
use crate::query::{CancellationToken, CheckLimits};
use crate::session::{CheckStatus, Session, UnknownReason};
use crate::term::Operator;

fn control() -> CheckControl {
    CheckControl::new(&CheckLimits::default())
}

macro_rules! fixture {
    ($name:literal) => {
        include_str!(concat!(
            "../../tests/fixtures/quantified-certification/",
            $name
        ))
    };
}

/// The ground answer of a lowered problem, searched through the engine's
/// ground view, as a check status.
fn status(view: &mut GroundView<'_>, lowering: &Lowering) -> CheckStatus {
    match view.search(lowering, &control()).unwrap() {
        EngineAnswer::Sat(_) => CheckStatus::Sat,
        EngineAnswer::Unsat(_) => CheckStatus::Unsat,
        EngineAnswer::Stopped(reason) => CheckStatus::Unknown(UnknownReason::Stopped(reason)),
        _ => CheckStatus::Unknown(UnknownReason::IncompleteReasoning),
    }
}

fn solve(query: &ReadQuery, lowering: &Lowering) -> CheckStatus {
    status(&mut GroundView::new(&query.snapshot), lowering)
}

/// Read, lower, saturate for `rounds` rounds within `budget` instances, solve.
fn refute(source: &str, rounds: usize, budget: usize) -> (CheckStatus, Lowering) {
    let query = read(source, false).unwrap();
    let mut lowering = Lowering::of_query(&query.snapshot).unwrap();
    lowering.saturate(rounds, budget, &control()).unwrap();
    let status = solve(&query, &lowering);
    (status, lowering)
}

#[test]
fn unused_uninterpreted_binders_keep_a_checked_nonempty_domain() {
    let query = read(
        "(declare-sort U 0)(declare-fun p () Bool)
         (assert (forall ((x U)) p))(assert (not p))",
        false,
    )
    .unwrap();
    let mut solve = QuantifiedSolve::new(
        &query.snapshot,
        LoopBudget {
            rounds: 1,
            lemmas: 8,
        },
    )
    .unwrap();
    assert!(matches!(solve.run(&control()), LoopOutcome::Unsat(_)));
}

#[test]
fn a_formula_and_its_dual_share_one_atom() {
    // exists x. p(x) is not (forall x. not p(x)): one atom, two complementary
    // literals, refuted with no lemma at all.
    let source = "(declare-sort U 0)(declare-fun p (U) Bool)
        (assert (exists ((x U)) (p x)))
        (assert (forall ((y U)) (not (p y))))";
    let (status, lowering) = refute(source, 0, 0);
    assert_eq!(lowering.atom_count(), 1);
    assert!(lowering.lemmas().is_empty());
    assert_eq!(status, CheckStatus::Unsat);
    // The same atom under another bound name, too.
    let (status, lowering) = refute(fixture!("check-negative-forall-unsat.smt2"), 0, 0);
    assert_eq!(lowering.atom_count(), 1);
    assert_eq!(status, CheckStatus::Unsat);
}

#[test]
fn reference_unsat_fixtures_are_refuted() {
    for (name, source) in [
        (
            "check-instance-unsat",
            fixture!("check-instance-unsat.smt2"),
        ),
        (
            "check-multipattern-unsat",
            fixture!("check-multipattern-unsat.smt2"),
        ),
        (
            "check-constant-witness-unsat",
            fixture!("check-constant-witness-unsat.smt2"),
        ),
        (
            "check-negative-forall-unsat",
            fixture!("check-negative-forall-unsat.smt2"),
        ),
    ] {
        let (status, _) = refute(source, 2, 1000);
        assert_eq!(status, CheckStatus::Unsat, "{name}");
    }
}

#[test]
fn reference_sat_fixtures_are_never_refuted() {
    for (name, source) in [
        ("check-witness-sat", fixture!("check-witness-sat.smt2")),
        (
            "check-dependent-witness-sat",
            fixture!("check-dependent-witness-sat.smt2"),
        ),
    ] {
        let (status, lowering) = refute(source, 3, 1000);
        assert_ne!(status, CheckStatus::Unsat, "{name}");
        assert!(!lowering.lemmas().is_empty(), "{name}");
    }
}

#[test]
fn a_false_universal_is_witnessed_by_a_counterexample() {
    // not (forall x. p(x)) and forall y. not p(y) hold with p false
    // everywhere. The Skolem constant k must falsify p; were it to satisfy
    // p, the instance of the second universal at k would refute a
    // satisfiable query.
    let source = "(declare-sort U 0)(declare-fun p (U) Bool)
        (assert (not (forall ((x U)) (p x))))
        (assert (forall ((y U)) (not (p y))))";
    let (status, lowering) = refute(source, 3, 1000);
    assert_eq!(status, CheckStatus::Sat);
    assert!(lowering.lemmas().len() >= 3);
}

#[test]
fn an_instance_is_needed_and_found_among_the_ground_terms() {
    // Without lemmas the abstraction is satisfiable; one round instantiates
    // forall x. p(x) at a, the only term of sort U.
    let (status, lowering) = refute(fixture!("check-instance-unsat.smt2"), 0, 0);
    assert_eq!(status, CheckStatus::Sat);
    assert!(lowering.lemmas().is_empty());
    let (status, lowering) = refute(fixture!("check-instance-unsat.smt2"), 1, 1000);
    assert_eq!(status, CheckStatus::Unsat);
    // One Skolem lemma, then instances at a and at the Skolem constant.
    assert_eq!(lowering.lemmas().len(), 3);
}

#[test]
fn a_nested_quantifier_becomes_an_atom_once_its_variable_is_substituted() {
    // forall x. exists y. r(x, y) at x := a yields exists y. r(a, y), the dual
    // of the second assertion's atom: the refutation needs that atom.
    let source = "(declare-sort U 0)(declare-fun a () U)(declare-fun r (U U) Bool)
        (assert (forall ((x U)) (exists ((y U)) (r x y))))
        (assert (forall ((y U)) (not (r a y))))";
    let (status, lowering) = refute(source, 0, 0);
    assert_eq!(status, CheckStatus::Sat);
    assert_eq!(lowering.atom_count(), 2);
    let (status, _) = refute(source, 1, 1000);
    assert_eq!(status, CheckStatus::Unsat);
}

#[test]
fn skolem_constants_are_fresh_per_atom_and_variable() {
    let source = "(declare-sort U 0)(declare-sort V 0)(declare-fun r (U V) Bool)
        (assert (not (forall ((x U) (y V)) (r x y))))
        (assert (exists ((z U)) (forall ((w V)) (r z w))))";
    let query = read(source, false).unwrap();
    let mut lowering = Lowering::of_query(&query.snapshot).unwrap();
    lowering.saturate(1, 0, &control()).unwrap_err();
    // The two root atoms are Skolemized in the first round, one constant per
    // variable of its own sort: x, y, then z. The inner forall w becomes an
    // atom only through z's lemma, and waits for the next round.
    let (u, v) = (query.sorts["U"], query.sorts["V"]);
    assert_eq!(lowering.witness_sorts(), &[u, v, u]);
    assert_eq!(lowering.atom_count(), 3);
    assert_ne!(solve(&query, &lowering), CheckStatus::Unsat);
}

#[test]
fn the_instance_budget_and_the_control_bound_the_work() {
    // f(x) feeds new terms to every round.
    let source = "(declare-sort U 0)(declare-fun a () U)(declare-fun f (U) U)
        (declare-fun p (U) Bool)
        (assert (forall ((x U)) (p (f x))))";
    let query = read(source, false).unwrap();
    let mut lowering = Lowering::of_query(&query.snapshot).unwrap();
    assert_eq!(
        lowering.saturate(10, 5, &control()),
        Err(Incomplete::Budget)
    );
    // One Skolem lemma and exactly five instances.
    assert_eq!(lowering.lemmas().len(), 6);
    let token = CancellationToken::new();
    token.cancel();
    let stopped = CheckControl::new(&CheckLimits {
        cancellation: Some(token),
        ..CheckLimits::default()
    });
    let mut lowering = Lowering::of_query(&query.snapshot).unwrap();
    assert_eq!(
        lowering.saturate(1, 100, &stopped),
        Err(Incomplete::Stopped(StopReason::Cancelled))
    );
    // Every atom Skolemized already: the stop is seen while enumerating.
    let mut lowering = Lowering::of_query(&query.snapshot).unwrap();
    lowering.saturate(1, 100, &control()).unwrap();
    assert_eq!(
        lowering.saturate(1, 100, &stopped),
        Err(Incomplete::Stopped(StopReason::Cancelled))
    );
    // And while matching.
    assert_eq!(
        lowering.match_triggers(100, &stopped),
        Err(Incomplete::Stopped(StopReason::Cancelled))
    );
}

/// Whether `formula` mentions a node `wanted` accepts.
fn mentions(formula: &Formula, wanted: &dyn Fn(&Formula) -> bool) -> bool {
    let mut stack = vec![formula];
    while let Some(formula) = stack.pop() {
        if wanted(formula) {
            return true;
        }
        match formula {
            Formula::Ground { arguments, .. } => stack.extend(arguments.iter()),
            Formula::Forall { body, .. } => stack.push(body),
            Formula::Bound { .. } | Formula::Witness { .. } | Formula::Atom(_) => {}
        }
    }
    false
}

fn constant(query: &ReadQuery, name: &str) -> impl Fn(&Formula) -> bool {
    let declaration = query.declarations[name];
    move |formula| {
        matches!(formula, Formula::Ground { operator: Operator::Apply(d), arguments, .. }
            if *d == declaration && arguments.is_empty())
    }
}

#[test]
fn an_existential_over_a_negation_shares_the_universal_atom() {
    // exists x. not p(x) is not (forall x. p(x)) once the double negation
    // is removed: one atom, refuted with no lemma.
    let source = "(declare-sort U 0)(declare-fun p (U) Bool)
        (assert (exists ((x U)) (not (p x))))
        (assert (forall ((y U)) (p y)))";
    let (status, lowering) = refute(source, 0, 0);
    assert_eq!(lowering.atom_count(), 1);
    assert_eq!(status, CheckStatus::Unsat);
}

#[test]
fn an_instance_pairs_the_tuple_outermost_first() {
    // forall x:U, y:V. r(x, y) at (a, b) is r(a, b): the outermost variable
    // takes the tuple's first term.
    let source = "(declare-sort U 0)(declare-sort V 0)
        (declare-fun a () U)(declare-fun b () V)(declare-fun r (U V) Bool)
        (assert (forall ((x U) (y V)) (r x y)))
        (assert (not (r a b)))";
    let query = read(source, false).unwrap();
    let mut lowering = Lowering::of_query(&query.snapshot).unwrap();
    let a = Lowering::of_query(&query.snapshot).unwrap().roots()[1].clone();
    let Formula::Ground { arguments, .. } = a else {
        panic!("a negation")
    };
    let Formula::Ground { arguments, .. } = &arguments[0] else {
        panic!("an application")
    };
    lowering
        .instantiate(super::AtomId(0), arguments, 10)
        .unwrap();
    let instance = &lowering.lemmas()[0];
    let r_ab = Formula::Ground {
        operator: Operator::Not,
        sort: query.sorts["Bool"],
        arguments: Box::new([Formula::Atom(super::AtomId(0))]),
    };
    assert_eq!(
        instance,
        &Formula::Ground {
            operator: Operator::Or,
            sort: query.sorts["Bool"],
            arguments: Box::new([
                r_ab,
                Formula::Ground {
                    operator: Operator::Apply(query.declarations["r"]),
                    sort: query.sorts["Bool"],
                    arguments: arguments.clone(),
                }
            ]),
        }
    );
    assert_eq!(solve(&query, &lowering), CheckStatus::Unsat);
}

#[test]
fn rounds_add_no_lemma_twice_and_every_lemma_is_closed() {
    // A second round over the same terms adds nothing; f(x) under the binder
    // is open and is never a term of an instance.
    let query = read(fixture!("check-instance-unsat.smt2"), false).unwrap();
    let mut lowering = Lowering::of_query(&query.snapshot).unwrap();
    lowering.saturate(5, 1000, &control()).unwrap();
    assert_eq!(lowering.lemmas().len(), 3);
    assert_eq!(solve(&query, &lowering), CheckStatus::Unsat);
    let source = "(declare-sort U 0)(declare-fun a () U)(declare-fun f (U) U)
        (declare-fun p (U) Bool)
        (assert (forall ((x U)) (p (f x))))";
    let query = read(source, false).unwrap();
    let mut lowering = Lowering::of_query(&query.snapshot).unwrap();
    lowering.saturate(3, 1000, &control()).unwrap();
    for lemma in lowering.lemmas() {
        assert!(!mentions(lemma, &|f| matches!(f, Formula::Bound { .. })));
    }
}

#[test]
fn a_boolean_variable_takes_both_constants() {
    let source = "(declare-fun p (Bool) Bool)
        (assert (forall ((b Bool)) (p b)))
        (assert (not (p true)))";
    let (status, _) = refute(source, 1, 100);
    assert_eq!(status, CheckStatus::Unsat);
    let source = "(declare-fun p (Bool) Bool)
        (assert (forall ((b Bool)) (p b)))
        (assert (not (p false)))";
    let (status, _) = refute(source, 1, 100);
    assert_eq!(status, CheckStatus::Unsat);
}

#[test]
fn older_terms_are_combined_first() {
    // Ground terms a, b, c in order of occurrence; four instances are the
    // tuples over a and b, and none mentions c or a Skolem constant.
    let source = "(declare-sort U 0)(declare-fun a () U)(declare-fun b () U)
        (declare-fun c () U)(declare-fun r (U U) Bool)
        (assert (or (r a a) (r b c)))
        (assert (forall ((x U) (y U)) (r x y)))";
    let query = read(source, false).unwrap();
    let mut lowering = Lowering::of_query(&query.snapshot).unwrap();
    assert_eq!(lowering.saturate(1, 4, &control()), Err(Incomplete::Budget));
    // One Skolem lemma, then the four instances.
    assert_eq!(lowering.lemmas().len(), 5);
    let c = constant(&query, "c");
    for lemma in &lowering.lemmas()[1..] {
        assert!(!mentions(lemma, &c));
        assert!(!mentions(lemma, &|f| matches!(f, Formula::Witness { .. })));
    }
    for name in ["a", "b"] {
        assert!(lowering.lemmas()[1..]
            .iter()
            .any(|lemma| mentions(lemma, &constant(&query, name))));
    }
}

#[test]
fn a_trigger_match_finds_the_needed_instance_alone() {
    // forall x. p(f(x)) has the trigger f(x); among twenty constants only
    // f(a) and the Skolem constant's f(k) are applications of f.
    let constants: String = (0..20)
        .map(|i| format!("(declare-fun b{i} () U)"))
        .collect();
    let distinct: String = (0..20).map(|i| format!(" b{i}")).collect();
    let source = format!(
        "(declare-sort U 0)(declare-fun a () U){constants}(declare-fun f (U) U)
        (declare-fun p (U) Bool)
        (assert (distinct a{distinct}))
        (assert (forall ((x U)) (p (f x))))
        (assert (not (p (f a))))"
    );
    let query = read(&source, false).unwrap();
    let mut lowering = Lowering::of_query(&query.snapshot).unwrap();
    assert_eq!(lowering.match_triggers(1000, &control()), Ok(2));
    assert_eq!(solve(&query, &lowering), CheckStatus::Unsat);
    let b0 = constant(&query, "b0");
    assert!(lowering.lemmas().iter().all(|lemma| !mentions(lemma, &b0)));
    // The next round sees the instances' applications, all matched already.
    assert_eq!(lowering.match_triggers(1000, &control()), Ok(0));
}

#[test]
fn a_repeated_variable_binds_one_term() {
    // forall x. p(g(x, x)) matches g(a, a), never g(a, b).
    let source = "(declare-sort U 0)(declare-fun a () U)(declare-fun b () U)
        (declare-fun g (U U) U)(declare-fun p (U) Bool)
        (assert (and (p (g a b)) (p (g a a))))
        (assert (forall ((x U)) (p (g x x))))";
    let query = read(source, false).unwrap();
    let mut lowering = Lowering::of_query(&query.snapshot).unwrap();
    // g(a, a) and the Skolem constant's g(k, k).
    assert_eq!(lowering.match_triggers(1000, &control()), Ok(2));
    let b = constant(&query, "b");
    assert!(lowering.lemmas()[1..]
        .iter()
        .all(|lemma| !mentions(lemma, &b)));
}

#[test]
fn a_nested_pattern_matches_its_own_heads_only() {
    // forall x y. p(f(g(x), y)) has the single trigger f(g(x), y). It
    // matches f(g(c), b), never f(h(a), b): g and h have one signature, and
    // the match compares the operators below the head.
    let source = "(declare-sort U 0)(declare-fun a () U)(declare-fun b () U)
        (declare-fun c () U)(declare-fun f (U U) U)(declare-fun g (U) U)
        (declare-fun h (U) U)(declare-fun p (U) Bool)
        (assert (and (p (f (h a) b)) (p (f (g c) b))))
        (assert (forall ((x U) (y U)) (p (f (g x) y))))";
    let query = read(source, false).unwrap();
    let mut lowering = Lowering::of_query(&query.snapshot).unwrap();
    // f(g(c), b) and the Skolem constants' f(g(k0), k1).
    assert_eq!(lowering.match_triggers(1000, &control()), Ok(2));
    let a = constant(&query, "a");
    assert!(lowering.lemmas().iter().all(|lemma| !mentions(lemma, &a)));
}

#[test]
fn a_multi_trigger_joins_its_patterns() {
    // forall x y. not p(x) or not q(y): no application mentions both
    // variables, so {p(x), q(y)} is one group, joined over p(a) and q(b).
    let source = "(declare-sort U 0)(declare-fun a () U)(declare-fun b () U)
        (declare-fun p (U) Bool)(declare-fun q (U) Bool)
        (assert (and (p a) (q b)))
        (assert (forall ((x U) (y U)) (or (not (p x)) (not (q y)))))";
    let query = read(source, false).unwrap();
    let mut lowering = Lowering::of_query(&query.snapshot).unwrap();
    // p over a and the Skolem constant, q over b and the other: four tuples.
    assert_eq!(lowering.match_triggers(1000, &control()), Ok(4));
    assert_eq!(solve(&query, &lowering), CheckStatus::Unsat);
}

#[test]
fn a_block_without_a_covering_application_has_no_trigger() {
    // x occurs only under the equality: no trigger, so no instance; the
    // enumeration still instantiates at a.
    let source = "(declare-sort U 0)(declare-fun a () U)(declare-fun b () U)
        (assert (forall ((x U)) (= x a)))
        (assert (not (= b a)))";
    let query = read(source, false).unwrap();
    let mut lowering = Lowering::of_query(&query.snapshot).unwrap();
    assert_eq!(lowering.match_triggers(1000, &control()), Ok(0));
    let mut view = GroundView::new(&query.snapshot);
    assert_eq!(status(&mut view, &lowering), CheckStatus::Sat);
    lowering.saturate(1, 1000, &control()).unwrap();
    assert_eq!(status(&mut view, &lowering), CheckStatus::Unsat);
}

#[test]
fn a_formula_deeper_than_the_walk_is_incomplete() {
    // Built node by node, so only the lowering walks the depth.
    let deep = |depth: usize| {
        let mut session = Session::new();
        let bool_sort = session.bool_sort();
        let p = session.declare("p", &[], bool_sort).unwrap();
        let yes = session.bool_const(true).unwrap();
        let assertion = session.assert(yes, None).unwrap();
        let seed = session.prepare_query(&[], CheckLimits::default()).unwrap();
        let mut builder = QuantifiedFixtureBuilder::new(&seed).unwrap();
        let mut node = builder.ground(Operator::Apply(p), bool_sort, &[]).unwrap();
        for _ in 0..depth {
            node = builder.ground(Operator::Not, bool_sort, &[node]).unwrap();
        }
        builder.assertion(assertion, node).unwrap();
        let snapshot = builder.finish(&control()).unwrap();
        Lowering::of_query(&snapshot).err()
    };
    assert_eq!(deep(super::MAX_DEPTH - 1), None);
    assert_eq!(deep(super::MAX_DEPTH + 1), Some(Incomplete::Depth));
}

#[test]
fn a_retired_query_is_not_lowered() {
    let mut query = read(fixture!("check-instance-unsat.smt2"), true).unwrap();
    query.session.pop(1).unwrap();
    assert_eq!(
        Lowering::of_query(&query.snapshot).err(),
        Some(Incomplete::Originals)
    );
}

/// One line per script named by `AXIOM_SMT_QUANT_PROBE`, solved by the
/// quantified solve within its default budget: the outcome, the rounds, the
/// search and check seconds, and the status the script states. With
/// `AXIOM_SMT_QUANT_PROBE_ARM=search` a refutation is not checked (the cost
/// arm); `AXIOM_SMT_QUANT_PROBE_FAULT` plants a fault before the check. A
/// measurement over library files, ignored by default; it prints after the
/// solve, outside every timed region.
#[test]
#[ignore = "a measurement over a named script"]
fn probe_named_script() {
    let Ok(path) = std::env::var("AXIOM_SMT_QUANT_PROBE") else {
        return;
    };
    let source = std::fs::read_to_string(&path).unwrap();
    let stated = ["unsat", "sat", "unknown"]
        .into_iter()
        .find(|status| source.contains(&format!("(set-info :status {status})")))
        .unwrap_or("none");
    let query = match read(&source, false) {
        Ok(query) => query,
        Err(error) => {
            let reason: String = error.chars().take(60).collect();
            println!("PROBE\t{path}\tunread\t{reason}");
            return;
        }
    };
    let searched_only = std::env::var("AXIOM_SMT_QUANT_PROBE_ARM").as_deref() == Ok("search");
    let fault = std::env::var("AXIOM_SMT_QUANT_PROBE_FAULT")
        .ok()
        .filter(|name| !name.is_empty())
        .map(|name| Fault::named(&name).unwrap_or_else(|| panic!("unknown fault {name}")));
    let control = control();
    let started = std::time::Instant::now();
    let mut solve = match QuantifiedSolve::new(&query.snapshot, LoopBudget::default()) {
        Ok(solve) => solve,
        Err(reason) => {
            println!("PROBE\t{path}\tunknown {reason:?}\trounds 0\tstated {stated}");
            return;
        }
    };
    let searched = solve.search(&control);
    let search = started.elapsed();
    let outcome = match searched {
        Err(outcome) => label(&outcome),
        Ok(()) if searched_only => "refuted".to_owned(),
        Ok(()) => match solve.steps() {
            Err(outcome) => label(&outcome),
            Ok(mut steps) => {
                if fault.is_some_and(|fault| !fault.plant(&mut steps)) {
                    "fault-not-applicable".to_owned()
                } else {
                    label(&check_refutation(&query.snapshot, steps, &control))
                }
            }
        },
    };
    let check = started.elapsed() - search;
    let rounds = solve.rounds();
    let lemmas = solve.lowering().lemmas().len();
    println!(
        "PROBE\t{path}\t{outcome}\trounds {rounds}\tsearch {:.3}\tcheck {:.3}\tstated {stated}\tlemmas {lemmas}",
        search.as_secs_f64(),
        check.as_secs_f64()
    );
}

/// A solve's outcome in one word, or its unknown's reason.
fn label(outcome: &LoopOutcome) -> String {
    match outcome {
        LoopOutcome::Unsat(_) => "unsat-checked".to_owned(),
        LoopOutcome::Unknown(reason) => format!("unknown {reason:?}"),
        LoopOutcome::Stopped(reason) => format!("stopped {reason:?}"),
    }
}

/// Why a lowering's UNSAT is not checked.
#[derive(Debug)]
enum Unchecked {
    /// The planted fault has nothing to alter in this certificate.
    NotApplicable,
    /// The check ended without an artifact.
    Loop(LoopOutcome),
}

/// A fault planted in a certificate before it is checked.
#[derive(Clone, Copy, Debug)]
enum Fault {
    /// The first instance lemma's instance is negated in its clause.
    AlteredClause,
    /// The second Skolem lemma takes the first one's witness identities.
    ReusedWitness,
    /// The first instance lemma whose vector term can be swapped for another
    /// closed term of its sort takes that term, its clause unchanged.
    WrongTerm,
}

impl Fault {
    fn named(name: &str) -> Option<Self> {
        match name {
            "altered-clause" => Some(Self::AlteredClause),
            "reused-witness" => Some(Self::ReusedWitness),
            "wrong-term" => Some(Self::WrongTerm),
            _ => None,
        }
    }

    /// Plant the fault; false when the certificate has nothing it alters.
    fn plant(self, steps: &mut [QuantifiedStep]) -> bool {
        match self {
            Self::AlteredClause => {
                let Some(claim) = steps.iter_mut().find_map(|step| match step {
                    QuantifiedStep::InstanceLemma(claim) => Some(claim),
                    _ => None,
                }) else {
                    return false;
                };
                let ClaimNode::Ground { arguments, .. } = &mut claim.clause else {
                    return false;
                };
                let instance = arguments[1].clone();
                arguments[1] = ClaimNode::Ground {
                    operator: Operator::Not,
                    sort: label_of(&instance),
                    arguments: Box::new([instance]),
                };
                true
            }
            Self::ReusedWitness => {
                let mut skolem = steps.iter_mut().filter_map(|step| match step {
                    QuantifiedStep::SkolemLemma(claim) => Some(claim),
                    _ => None,
                });
                let (Some(first), Some(second)) = (skolem.next(), skolem.next()) else {
                    return false;
                };
                let old: Vec<FreshSymbol> = first.vector.iter().filter_map(fresh_symbol).collect();
                let new: Vec<FreshSymbol> = second.vector.iter().filter_map(fresh_symbol).collect();
                let (Some(&old), Some(&new)) = (old.first(), new.first()) else {
                    return false;
                };
                rename(&mut second.vector[..], new, old);
                rename(std::slice::from_mut(&mut second.clause), new, old);
                true
            }
            Self::WrongTerm => {
                let mut terms: Vec<ClaimNode> = Vec::new();
                for step in steps.iter() {
                    if let QuantifiedStep::InstanceLemma(claim) = step {
                        terms.extend(claim.vector.iter().cloned());
                    }
                }
                for step in steps.iter_mut() {
                    let QuantifiedStep::InstanceLemma(claim) = step else {
                        continue;
                    };
                    let current = format!("{:?}", claim.vector[0]);
                    let sort = label_of(&claim.vector[0]);
                    if let Some(other) = terms
                        .iter()
                        .find(|term| label_of(term) == sort && format!("{term:?}") != current)
                    {
                        claim.vector[0] = other.clone();
                        return true;
                    }
                }
                false
            }
        }
    }
}

fn label_of(node: &ClaimNode) -> crate::term::Sort {
    match node {
        ClaimNode::Ground { sort, .. }
        | ClaimNode::Bound { sort, .. }
        | ClaimNode::Fresh { sort, .. } => *sort,
        ClaimNode::Forall { .. } | ClaimNode::Exists { .. } => {
            unreachable!("a vector term or an instance is no quantifier here")
        }
    }
}

fn fresh_symbol(node: &ClaimNode) -> Option<FreshSymbol> {
    match node {
        ClaimNode::Fresh { symbol, .. } => Some(*symbol),
        _ => None,
    }
}

/// Every occurrence of fresh symbol `from` renamed `to`.
fn rename(nodes: &mut [ClaimNode], from: FreshSymbol, to: FreshSymbol) {
    let mut stack: Vec<&mut ClaimNode> = nodes.iter_mut().collect();
    while let Some(node) = stack.pop() {
        match node {
            ClaimNode::Fresh {
                symbol, arguments, ..
            } => {
                if *symbol == from {
                    *symbol = to;
                }
                stack.extend(arguments.iter_mut());
            }
            ClaimNode::Ground { arguments, .. } => stack.extend(arguments.iter_mut()),
            ClaimNode::Forall { body, .. } | ClaimNode::Exists { body, .. } => stack.push(body),
            ClaimNode::Bound { .. } => {}
        }
    }
}

/// Check the lowering's certificate with the solve's own check, a planted
/// fault applied first.
fn certify(
    query: &ReadQuery,
    lowering: &Lowering,
    fault: Option<Fault>,
) -> Result<QuantifiedRefutation, Unchecked> {
    let mut steps = lowering.certificate(&query.snapshot).unwrap();
    if let Some(fault) = fault {
        if !fault.plant(&mut steps) {
            return Err(Unchecked::NotApplicable);
        }
    }
    match check_refutation(&query.snapshot, steps, &control()) {
        LoopOutcome::Unsat(refutation) => Ok(refutation),
        other => Err(Unchecked::Loop(other)),
    }
}

/// Have the checker build the ground query of `facts`, decide it at the Full
/// evidence level, and hand the decision's certificate checker back.
fn decide(
    checker: &mut QuantifiedChecker<'_>,
    facts: &[FactId],
    budget: &InstanceBudget,
) -> Result<(), Verdict> {
    let control = control();
    let query = checker.ground_query(facts, budget, &control)?;
    let mut stats = crate::engine::encode::EngineStats::default();
    let (_, certificate) =
        crate::engine::encode::solve_fully_checked(query.snapshot(), &control, &mut stats);
    checker.ground_refuted(&query, &certificate)
}

/// The refusal a certificate gets, if any.
fn refusal(query: &ReadQuery, lowering: &Lowering, fault: Option<Fault>) -> Option<Refusal> {
    match certify(query, lowering, fault) {
        Err(Unchecked::Loop(LoopOutcome::Unknown(LoopUnknown::Unchecked {
            verdict: Verdict::Refused(refusal),
            ..
        }))) => Some(refusal),
        Ok(_) => None,
        Err(other) => panic!("neither checked nor refused: {other:?}"),
    }
}

#[test]
fn reference_unsat_fixtures_are_checked_end_to_end() {
    for (name, source) in [
        (
            "check-instance-unsat",
            fixture!("check-instance-unsat.smt2"),
        ),
        (
            "check-multipattern-unsat",
            fixture!("check-multipattern-unsat.smt2"),
        ),
        (
            "check-constant-witness-unsat",
            fixture!("check-constant-witness-unsat.smt2"),
        ),
        (
            "check-negative-forall-unsat",
            fixture!("check-negative-forall-unsat.smt2"),
        ),
    ] {
        let (status, lowering) = refute(source, 2, 1000);
        assert_eq!(status, CheckStatus::Unsat, "{name}");
        let query = read(source, false).unwrap();
        let mut checked = Lowering::of_query(&query.snapshot).unwrap();
        checked.saturate(2, 1000, &control()).unwrap();
        assert_eq!(checked.lemmas().len(), lowering.lemmas().len(), "{name}");
        let refutation =
            certify(&query, &checked, None).unwrap_or_else(|why| panic!("{name}: {why:?}"));
        assert!(refutation.refutes(&query.snapshot), "{name}");
    }
}

#[test]
fn a_nested_existential_and_a_dual_atom_are_checked() {
    // The nested existential reaches the ground query only through an
    // instance; the second assertion's universal is its dual.
    let source = "(declare-sort U 0)(declare-fun a () U)(declare-fun r (U U) Bool)
        (assert (forall ((x U)) (exists ((y U)) (r x y))))
        (assert (forall ((y U)) (not (r a y))))";
    let query = read(source, false).unwrap();
    let mut lowering = Lowering::of_query(&query.snapshot).unwrap();
    lowering.saturate(1, 1000, &control()).unwrap();
    assert!(certify(&query, &lowering, None).is_ok());
}

#[test]
fn a_satisfiable_query_is_never_checked_unsat() {
    // The lemmas hold, but the ground query of a satisfiable query is
    // satisfiable: no artifact.
    for source in [
        fixture!("check-witness-sat.smt2"),
        fixture!("check-dependent-witness-sat.smt2"),
    ] {
        let query = read(source, false).unwrap();
        let mut lowering = Lowering::of_query(&query.snapshot).unwrap();
        lowering.saturate(3, 1000, &control()).unwrap();
        assert_eq!(
            refusal(&query, &lowering, None),
            Some(Refusal::GroundNotRefuted)
        );
    }
}

/// A query refuted with two Skolem lemmas and instances, for the planted
/// faults.
fn faulted() -> (ReadQuery, Lowering) {
    let source = "(declare-sort U 0)(declare-fun a () U)(declare-fun b () U)
        (declare-fun p (U) Bool)(declare-fun q (U) Bool)
        (assert (forall ((x U)) (p x)))
        (assert (forall ((y U)) (q y)))
        (assert (or (not (p a)) (not (q b))))";
    let query = read(source, false).unwrap();
    let mut lowering = Lowering::of_query(&query.snapshot).unwrap();
    lowering.saturate(1, 1000, &control()).unwrap();
    assert!(certify(&query, &lowering, None).is_ok());
    (query, lowering)
}

#[test]
fn an_altered_lemma_clause_vetoes_the_unsat() {
    let (query, lowering) = faulted();
    assert!(matches!(
        refusal(&query, &lowering, Some(Fault::AlteredClause)),
        Some(Refusal::ConclusionDiffers { .. })
    ));
}

#[test]
fn a_reused_skolem_witness_vetoes_the_unsat() {
    let (query, lowering) = faulted();
    assert_eq!(
        refusal(&query, &lowering, Some(Fault::ReusedWitness)),
        Some(Refusal::NotFresh { position: 0 })
    );
}

#[test]
fn an_instance_with_a_wrong_term_vetoes_the_unsat() {
    let (query, lowering) = faulted();
    assert!(matches!(
        refusal(&query, &lowering, Some(Fault::WrongTerm)),
        Some(Refusal::ConclusionDiffers { .. })
    ));
}

#[test]
fn a_retired_query_leaves_no_artifact() {
    let mut query = read(fixture!("check-instance-unsat.smt2"), true).unwrap();
    let mut lowering = Lowering::of_query(&query.snapshot).unwrap();
    lowering.saturate(1, 1000, &control()).unwrap();
    let steps = lowering.certificate(&query.snapshot).unwrap();
    let mut checker = QuantifiedChecker::new(&query.snapshot);
    let budget = InstanceBudget::default();
    let mut facts = Vec::new();
    for step in steps {
        facts.extend(checker.step(step, &budget, &control()).unwrap());
    }
    decide(&mut checker, &facts, &budget).unwrap();
    query.session.pop(1).unwrap();
    assert_eq!(checker.finalize().err(), Some(StreamOutcome::Stale));
}

#[test]
fn a_ground_query_of_the_originals_alone_is_not_refuted() {
    // forall x. p(x) is an atom the ground query may make true: without the
    // instance lemma nothing refutes not p(a).
    let query = read(fixture!("check-instance-unsat.smt2"), false).unwrap();
    let lowering = Lowering::of_query(&query.snapshot).unwrap();
    assert_eq!(
        refusal(&query, &lowering, None),
        Some(Refusal::GroundNotRefuted)
    );
}

#[test]
fn an_existential_original_binds_the_atom_of_its_dual_universal() {
    // exists x. not p(x) is the negation of forall y. p(y): one atom, refuted
    // with no lemma; exists x. p(x) has another atom and is not.
    let dual = "(declare-sort U 0)(declare-fun p (U) Bool)
        (assert (exists ((x U)) (not (p x))))
        (assert (forall ((y U)) (p y)))";
    let query = read(dual, false).unwrap();
    let lowering = Lowering::of_query(&query.snapshot).unwrap();
    assert!(certify(&query, &lowering, None).is_ok());
    let other = "(declare-sort U 0)(declare-fun p (U) Bool)
        (assert (exists ((x U)) (p x)))
        (assert (forall ((y U)) (p y)))";
    let query = read(other, false).unwrap();
    let lowering = Lowering::of_query(&query.snapshot).unwrap();
    assert_eq!(
        refusal(&query, &lowering, None),
        Some(Refusal::GroundNotRefuted)
    );
}

#[test]
fn a_certificate_of_another_ground_query_is_refused() {
    // Two ground queries of one stream: the refuted one's certificate does
    // not refute the other.
    let query = read(fixture!("check-instance-unsat.smt2"), false).unwrap();
    let mut lowering = Lowering::of_query(&query.snapshot).unwrap();
    lowering.saturate(1, 1000, &control()).unwrap();
    let mut checker = QuantifiedChecker::new(&query.snapshot);
    let budget = InstanceBudget::default();
    let mut facts = Vec::new();
    for step in lowering.certificate(&query.snapshot).unwrap() {
        facts.extend(checker.step(step, &budget, &control()).unwrap());
    }
    let control = control();
    let refuted = checker.ground_query(&facts, &budget, &control).unwrap();
    let originals = checker
        .ground_query(&facts[..2], &budget, &control)
        .unwrap();
    let mut stats = crate::engine::encode::EngineStats::default();
    let (_, certificate) =
        crate::engine::encode::solve_fully_checked(refuted.snapshot(), &control, &mut stats);
    assert_eq!(
        checker.ground_refuted(&originals, &certificate),
        Err(Verdict::Refused(Refusal::GroundNotRefuted))
    );
}

/// A control whose token the caller cancels.
fn cancellable() -> (CancellationToken, CheckControl) {
    let token = CancellationToken::new();
    let control = CheckControl::new(&CheckLimits {
        cancellation: Some(token.clone()),
        ..CheckLimits::default()
    });
    (token, control)
}

#[test]
fn a_refuted_query_is_unsat_with_the_checkers_artifact() {
    let query = read(fixture!("check-instance-unsat.smt2"), false).unwrap();
    let mut solve = QuantifiedSolve::new(&query.snapshot, LoopBudget::default()).unwrap();
    match solve.run(&control()) {
        LoopOutcome::Unsat(refutation) => assert!(refutation.refutes(&query.snapshot)),
        other => panic!("not refuted: {other:?}"),
    }
    assert_eq!(solve.rounds(), 2);
}

#[test]
fn trigger_definitions_expose_nested_witnesses_without_identifying_constants() {
    for (definition, contradiction) in [("(= a (f a))", true), ("(= (f b) a)", false)] {
        let query = read(
            &format!(
                "(set-logic UF)
                 (declare-sort U 0)
                 (declare-fun a () U)
                 (declare-fun b () U)
                 (declare-fun f (U) U)
                 (declare-fun p (U U U) Bool)
                 (declare-fun q (U U) Bool)
                 (declare-fun r (U) Bool)
                 (assert {definition})
                 (assert (p a b b))
                 (assert (forall ((x U) (y U) (z U))
                     (=> (p (f x) y z) (exists ((w U)) (q x w)))))
                 (assert (forall ((x U) (w U)) (=> (q x w) (r x))))
                 (assert (not (r a)))
                 (check-sat)"
            ),
            false,
        )
        .unwrap();
        let proposal = QuantifiedSolve::definition_search(&query.snapshot, &control());
        if !contradiction {
            assert!(proposal.is_none());
            continue;
        }
        let steps = proposal.unwrap().steps().unwrap();
        match check_refutation(&query.snapshot, steps, &control()) {
            LoopOutcome::Unsat(proof) => assert!(proof.refutes(&query.snapshot)),
            other => panic!("not refuted: {other:?}"),
        }
    }
}

#[test]
fn compound_terms_can_expose_nested_universals_without_assuming_the_guard() {
    for (premise, contradiction) in [
        ("(assert (forall ((i I)) (p (pair a (embed i)))))", true),
        ("", false),
    ] {
        let query = read(
            &format!(
                "(set-logic UF)
                 (declare-sort I 0)
                 (declare-sort S 0)
                 (declare-sort T 0)
                 (declare-fun c () I)
                 (declare-fun a () S)
                 (declare-fun embed (I) S)
                 (declare-fun pair (S S) T)
                 (declare-fun p (T) Bool)
                 (declare-fun q (I) Bool)
                 {premise}
                 (assert (forall ((t T)) (=> (p t) (forall ((i I)) (q i)))))
                 (assert (not (q c)))
                 (check-sat)"
            ),
            false,
        )
        .unwrap();
        let mut solve = QuantifiedSolve::new(
            &query.snapshot,
            LoopBudget {
                rounds: 2,
                lemmas: 64,
            },
        )
        .unwrap();
        match solve.run(&control()) {
            LoopOutcome::Unsat(proof) if contradiction => assert!(proof.refutes(&query.snapshot)),
            LoopOutcome::Unknown(_) if !contradiction => {}
            other => panic!("unexpected result: {other:?}"),
        }
    }
}

#[test]
fn constant_tuples_refute_only_what_the_original_scope_implies() {
    for (alias, contradiction) in [("(assert (= a b))", true), ("", false)] {
        let query = read(
            &format!(
                "(set-logic UF)
                 (declare-sort U 0)
                 (declare-fun a () U)
                 (declare-fun b () U)
                 (declare-fun c () U)
                 (declare-fun P (U U) Bool)
                 (declare-fun R (U U) Bool)
                 {alias}
                 (assert (P a c))
                 (assert (not (R c b)))
                 (assert (forall ((x U) (y U)) (=> (P x y) (R y x))))
                 (check-sat)"
            ),
            false,
        )
        .unwrap();
        let solve = QuantifiedSolve::new(&query.snapshot, LoopBudget::default()).unwrap();
        let narrowed = solve.constant_search(&control());
        if !contradiction {
            assert!(narrowed.is_none());
            continue;
        }
        let steps = narrowed.unwrap().steps().unwrap();
        match check_refutation(&query.snapshot, steps, &control()) {
            LoopOutcome::Unsat(proof) => assert!(proof.refutes(&query.snapshot)),
            other => panic!("not refuted: {other:?}"),
        }
    }
}

#[test]
fn ground_goal_uses_a_relation_from_a_fact_and_checks_the_full_scope() {
    let query = read(
        &format!(
            "(set-logic UF)
             (declare-sort U 0)
             (declare-fun a () U)
             (declare-fun b () U)
             (declare-fun f (U) U)
             (declare-fun P (U U) Bool)
             (declare-fun Other (U) Bool)
             {}
             (assert (forall ((x U) (y U)) (=> (P x y) (= (f x) y))))
             (assert (P a b))
             (assert (not (= (f a) b)))
             (check-sat)",
            "(assert (forall ((v U)) (Other v)))".repeat(64)
        ),
        false,
    )
    .unwrap();
    let solve = QuantifiedSolve::new(&query.snapshot, LoopBudget::default()).unwrap();
    let reduced = solve.goal_search(&control()).unwrap();
    match check_refutation(&query.snapshot, reduced.steps().unwrap(), &control()) {
        LoopOutcome::Unsat(proof) => assert!(proof.refutes(&query.snapshot)),
        other => panic!("not refuted: {other:?}"),
    }
}

#[test]
fn witness_rules_refute_a_denied_existential_in_the_original_scope() {
    let query = read(
        &format!(
            "(set-logic UF)
             (declare-sort U 0)
             (declare-fun a () U)
             (declare-fun P (U) Bool)
             (declare-fun R (U U) Bool)
             (declare-fun Other (U) Bool)
             {}
             (assert (forall ((x U)) (=> (P x) (exists ((y U)) (R x y)))))
             (assert (P a))
             (assert (not (exists ((z U)) (R a z))))
             (check-sat)",
            "(assert (forall ((v U)) (Other v)))".repeat(64)
        ),
        false,
    )
    .unwrap();
    let solve = QuantifiedSolve::new(&query.snapshot, LoopBudget::default()).unwrap();
    let reduced = solve.witness_search(&control()).unwrap();
    match check_refutation(&query.snapshot, reduced.steps().unwrap(), &control()) {
        LoopOutcome::Unsat(proof) => assert!(proof.refutes(&query.snapshot)),
        other => panic!("not refuted: {other:?}"),
    }
}

#[test]
fn negated_seed_proves_a_goal_with_an_unrelated_positive_fact() {
    let query = read(
        "(set-logic UF)
         (declare-sort U 0)
         (declare-fun a () U)
         (declare-fun P (U) Bool)
         (declare-fun Other (U) Bool)
         (assert (Other a))
         (assert (forall ((x U)) (P x)))
         (assert (not (P a)))
         (check-sat)",
        false,
    )
    .unwrap();
    let solve = QuantifiedSolve::new(&query.snapshot, LoopBudget::default()).unwrap();
    let reduced = solve
        .relevant_search(&control(), Selection::Negated)
        .unwrap();
    match check_refutation(&query.snapshot, reduced.steps().unwrap(), &control()) {
        LoopOutcome::Unsat(proof) => assert!(proof.refutes(&query.snapshot)),
        other => panic!("not refuted: {other:?}"),
    }
}

#[test]
fn rare_goal_constants_connect_an_existential_witness_to_its_consequence() {
    let query = read(
        "(set-logic UF)
         (declare-sort U 0)
         (declare-fun a () U)
         (declare-fun b () U)
         (declare-fun P (U) Bool)
         (declare-fun Other (U) Bool)
         (assert (forall ((x U)) (Other x)))
         (assert (exists ((x U)) (P x)))
         (assert (forall ((x U)) (=> (P x) (= a b))))
         (assert (not (= a b)))
         (check-sat)",
        false,
    )
    .unwrap();
    let solve = QuantifiedSolve::new(&query.snapshot, LoopBudget::default()).unwrap();
    let reduced = solve
        .relevant_search(&control(), Selection::RareConstants)
        .unwrap();
    match check_refutation(&query.snapshot, reduced.steps().unwrap(), &control()) {
        LoopOutcome::Unsat(proof) => assert!(proof.refutes(&query.snapshot)),
        other => panic!("not refuted: {other:?}"),
    }
}

#[test]
fn a_negated_universal_can_use_a_function_outside_its_vocabulary() {
    let query = read(
        "(set-logic UF)
         (declare-sort U 0)
         (declare-fun a () U)
         (declare-fun P (U) Bool)
         (declare-fun Q (U) Bool)
         (declare-fun R (U) Bool)
         (assert (exists ((x U)) (= x a)))
         (assert (forall ((x U)) (=> (P x) (R x))))
         (assert (forall ((x U)) (=> (R x) (Q x))))
         (assert (not (forall ((x U)) (=> (P x) (Q x)))))
         (check-sat)",
        false,
    )
    .unwrap();
    let solve = QuantifiedSolve::new(&query.snapshot, LoopBudget::default()).unwrap();
    let reduced = solve
        .relevant_search(&control(), Selection::Conjecture)
        .unwrap();
    match check_refutation(&query.snapshot, reduced.steps().unwrap(), &control()) {
        LoopOutcome::Unsat(proof) => assert!(proof.refutes(&query.snapshot)),
        other => panic!("not refuted: {other:?}"),
    }
}

#[test]
fn rare_predicates_can_bridge_two_goal_facts_through_a_fresh_symbol() {
    let query = read(
        "(set-logic UF)
         (declare-sort U 0)
         (declare-fun a () U)
         (declare-fun P (U) Bool)
         (declare-fun R (U) Bool)
         (declare-fun Q (U) Bool)
         (declare-fun Unused (U) Bool)
         (assert (forall ((x U)) (Unused x)))
         (assert (forall ((x U)) (=> (P x) (R x))))
         (assert (forall ((x U)) (=> (R x) (Q x))))
         (assert (P a))
         (assert (not (Q a)))
         (check-sat)",
        false,
    )
    .unwrap();
    let solve = QuantifiedSolve::new(&query.snapshot, LoopBudget::default()).unwrap();
    assert!(solve
        .relevant_search(&control(), Selection::Local)
        .is_none());
    assert!(solve
        .relevant_search(&control(), Selection::Negated)
        .is_none());
    let reduced = solve.relevant_search(&control(), Selection::Rare).unwrap();
    match check_refutation(&query.snapshot, reduced.steps().unwrap(), &control()) {
        LoopOutcome::Unsat(proof) => assert!(proof.refutes(&query.snapshot)),
        other => panic!("not refuted: {other:?}"),
    }
}

#[test]
fn a_proof_from_selected_axioms_checks_against_every_original() {
    let query = read(
        "(set-logic UF)
         (declare-sort U 0)
         (declare-fun a () U)
         (declare-fun P (U) Bool)
         (declare-fun Q (U) Bool)
         (assert (forall ((x U)) (Q x)))
         (assert (forall ((x U)) (=> (= x a) (P x))))
         (assert (not (P a)))
         (check-sat)",
        false,
    )
    .unwrap();
    let solve = QuantifiedSolve::new(&query.snapshot, LoopBudget::default()).unwrap();
    let probe = control().within_work(0);
    assert!(solve.relevant_search(&probe, Selection::Local).is_none());
    let reduced = solve.relevant_search(&control(), Selection::Local).unwrap();
    let steps = reduced.steps().unwrap();
    assert_eq!(
        steps
            .iter()
            .filter(|step| matches!(step, QuantifiedStep::Original(_)))
            .count(),
        3
    );
    match check_refutation(&query.snapshot, steps, &control()) {
        LoopOutcome::Unsat(refutation) => assert!(refutation.refutes(&query.snapshot)),
        other => panic!("not refuted: {other:?}"),
    }
}

#[test]
fn a_quantified_sat_stays_unknown() {
    // The plain witness saturates: a round adds nothing. The dependent
    // witness's rounds keep adding terms until the round budget ends them.
    for (source, expected) in [
        (
            fixture!("check-witness-sat.smt2"),
            LoopUnknown::IncompleteReasoning,
        ),
        (
            fixture!("check-dependent-witness-sat.smt2"),
            LoopUnknown::RoundBudget,
        ),
    ] {
        let query = read(source, false).unwrap();
        let mut solve = QuantifiedSolve::new(&query.snapshot, LoopBudget::default()).unwrap();
        match solve.run(&control()) {
            LoopOutcome::Unknown(reason) => assert_eq!(reason, expected),
            other => panic!("{other:?}"),
        }
    }
}

#[test]
fn a_rejected_skolem_certificate_vetoes_the_unsat_without_an_artifact() {
    let (query, _) = faulted();
    let mut solve = QuantifiedSolve::new(&query.snapshot, LoopBudget::default()).unwrap();
    solve.search(&control()).unwrap();
    let mut steps = solve.steps().unwrap();
    assert!(Fault::ReusedWitness.plant(&mut steps));
    let outcome = check_refutation(&query.snapshot, steps, &control());
    assert!(
        matches!(
            outcome,
            LoopOutcome::Unknown(LoopUnknown::Unchecked {
                verdict: Verdict::Refused(Refusal::NotFresh { position: 0 }),
                ..
            })
        ),
        "{outcome:?}"
    );
    // The same refutation unplanted is checked.
    let steps = solve.steps().unwrap();
    assert!(matches!(
        check_refutation(&query.snapshot, steps, &control()),
        LoopOutcome::Unsat(_)
    ));
}

#[test]
fn a_stop_mid_loop_is_stopped_without_an_artifact() {
    // Stopped before round zero: the engine's search stops.
    let query = read(fixture!("check-instance-unsat.smt2"), false).unwrap();
    let mut solve = QuantifiedSolve::new(&query.snapshot, LoopBudget::default()).unwrap();
    let (token, stopping) = cancellable();
    token.cancel();
    assert!(matches!(
        solve.round(&stopping),
        Err(LoopOutcome::Stopped(StopReason::Cancelled))
    ));
    // Round zero searches and finds the ground problem open; the stop comes
    // before round one adds its first lemma.
    let mut solve = QuantifiedSolve::new(&query.snapshot, LoopBudget::default()).unwrap();
    let (token, stopping) = cancellable();
    assert!(matches!(solve.round(&stopping), Ok(false)));
    token.cancel();
    assert!(matches!(
        solve.round(&stopping),
        Err(LoopOutcome::Stopped(StopReason::Cancelled))
    ));
    assert_eq!(solve.lowering().lemmas().len(), 0);
    // Refuted, then stopped before the check finishes.
    let mut solve = QuantifiedSolve::new(&query.snapshot, LoopBudget::default()).unwrap();
    solve.search(&control()).unwrap();
    let (token, stopping) = cancellable();
    token.cancel();
    let steps = solve.steps().unwrap();
    assert!(matches!(
        check_refutation(&query.snapshot, steps, &stopping),
        LoopOutcome::Stopped(StopReason::Cancelled)
    ));
}

#[test]
fn the_round_budget_is_exact() {
    // One lemma round refutes this query.
    let query = read(fixture!("check-instance-unsat.smt2"), false).unwrap();
    let budget = |rounds| LoopBudget {
        rounds,
        ..LoopBudget::default()
    };
    let mut solve = QuantifiedSolve::new(&query.snapshot, budget(1)).unwrap();
    assert!(matches!(solve.run(&control()), LoopOutcome::Unsat(_)));
    let mut solve = QuantifiedSolve::new(&query.snapshot, budget(0)).unwrap();
    assert!(matches!(
        solve.run(&control()),
        LoopOutcome::Unknown(LoopUnknown::RoundBudget)
    ));
}

#[test]
fn the_lemma_budget_is_exact() {
    // The Skolem lemma, then the matched instance at a: two lemmas refute
    // the query, and the enumeration's instance at the witness is not
    // charged once the budget is spent.
    let query = read(fixture!("check-instance-unsat.smt2"), false).unwrap();
    let budget = |lemmas| LoopBudget {
        lemmas,
        ..LoopBudget::default()
    };
    let mut solve = QuantifiedSolve::new(&query.snapshot, budget(2)).unwrap();
    assert!(matches!(solve.run(&control()), LoopOutcome::Unsat(_)));
    assert_eq!(solve.lowering().lemmas().len(), 2);
    for spent in [1, 0] {
        let mut solve = QuantifiedSolve::new(&query.snapshot, budget(spent)).unwrap();
        assert!(matches!(
            solve.run(&control()),
            LoopOutcome::Unknown(LoopUnknown::LemmaBudget)
        ));
        assert_eq!(solve.lowering().lemmas().len(), spent);
    }
}

#[test]
fn no_internal_symbol_reaches_the_users_session() {
    // The solve declares its atoms, witnesses and copies in its own view
    // and checks there: the user's session knows none of those names and was
    // never checked, so it holds no model to read a value from.
    for source in [
        fixture!("check-instance-unsat.smt2"),
        fixture!("check-witness-sat.smt2"),
    ] {
        let query = read(source, false).unwrap();
        let mut solve = QuantifiedSolve::new(&query.snapshot, LoopBudget::default()).unwrap();
        solve.run(&control());
        let names = solve.view().names();
        assert!(names.iter().any(|name| name.starts_with('q')));
        assert!(names.iter().any(|name| name.starts_with('k')));
        for name in names {
            assert!(query.session.lookup_declaration(name).is_err(), "{name}");
            assert!(query.session.lookup_sort(name).is_err(), "{name}");
        }
        assert_eq!(query.session.check_status(), None);
    }
}

#[cfg(feature = "proofs")]
#[test]
fn a_certificate_does_not_certify_an_altered_copy_of_its_query() {
    // A copy of the refuted ground query shares its capture, but its first
    // assertion is replaced by its second: the certificate of the ground
    // query is bound to the ground query's assertions, not the copy's.
    let query = read(fixture!("check-instance-unsat.smt2"), false).unwrap();
    let mut lowering = Lowering::of_query(&query.snapshot).unwrap();
    lowering.saturate(1, 1000, &control()).unwrap();
    let mut checker = QuantifiedChecker::new(&query.snapshot);
    let budget = InstanceBudget::default();
    let mut facts = Vec::new();
    for step in lowering.certificate(&query.snapshot).unwrap() {
        facts.extend(checker.step(step, &budget, &control()).unwrap());
    }
    let control = control();
    let ground = checker.ground_query(&facts, &budget, &control).unwrap();
    let mut stats = crate::engine::encode::EngineStats::default();
    let (_, certificate) =
        crate::engine::encode::solve_fully_checked(ground.snapshot(), &control, &mut stats);
    let full = crate::certify::UnsatEvidenceLevel::Full;
    assert!(certificate.certifies(ground.snapshot(), full));
    let mut copy = ground.snapshot().clone();
    let second = copy.assertions()[1].term;
    copy.replace_assertion_term_for_test(second);
    assert!(!certificate.certifies(&copy, full));
}

/// A stream that accepted the refutation of the instance fixture, and the
/// facts it accepted.
fn refuting_stream(query: &ReadQuery) -> (QuantifiedChecker<'_>, Vec<FactId>) {
    let mut lowering = Lowering::of_query(&query.snapshot).unwrap();
    lowering.saturate(1, 1000, &control()).unwrap();
    let mut checker = QuantifiedChecker::new(&query.snapshot);
    let mut facts = Vec::new();
    for step in lowering.certificate(&query.snapshot).unwrap() {
        facts.extend(
            checker
                .step(step, &InstanceBudget::default(), &control())
                .unwrap(),
        );
    }
    (checker, facts)
}

#[test]
fn a_ground_query_certified_only_at_the_lemma_level_is_not_refuted() {
    // Lemma evidence trusts learned clauses; the stream needs Full.
    let query = read(fixture!("check-instance-unsat.smt2"), false).unwrap();
    let (mut checker, facts) = refuting_stream(&query);
    let control = control();
    let budget = InstanceBudget::default();
    let ground = checker.ground_query(&facts, &budget, &control).unwrap();
    let lemma = crate::certify::UnsatEvidenceLevel::Lemma;
    let mut stats = crate::engine::encode::EngineStats::default();
    let (_, certificate) =
        crate::engine::encode::solve_lemma_checked(ground.snapshot(), &control, &mut stats);
    assert!(certificate.certifies(ground.snapshot(), lemma));
    assert_eq!(
        checker.ground_refuted(&ground, &certificate),
        Err(Verdict::Refused(Refusal::GroundNotRefuted))
    );
}

#[test]
fn a_certified_ground_query_of_another_stream_is_foreign() {
    // Both streams accepted the same facts and each built a ground query; the
    // second's is certified at Full, and the first stream refuses it as not
    // its own.
    let query = read(fixture!("check-instance-unsat.smt2"), false).unwrap();
    let (mut checker, own_facts) = refuting_stream(&query);
    let (mut other, facts) = refuting_stream(&query);
    let control = control();
    let budget = InstanceBudget::default();
    checker.ground_query(&own_facts, &budget, &control).unwrap();
    let foreign = other.ground_query(&facts, &budget, &control).unwrap();
    let mut stats = crate::engine::encode::EngineStats::default();
    let (_, certificate) =
        crate::engine::encode::solve_fully_checked(foreign.snapshot(), &control, &mut stats);
    assert!(certificate.certifies(foreign.snapshot(), crate::certify::UnsatEvidenceLevel::Full));
    assert_eq!(
        checker.ground_refuted(&foreign, &certificate),
        Err(Verdict::Refused(Refusal::ForeignCapture))
    );
}

#[test]
fn original_lowering_observes_stop_during_shared_expansion() {
    use std::cell::Cell;
    use std::rc::Rc;
    use std::time::Duration;

    let query = read(
        "(declare-sort U 0)(declare-fun p (U) Bool)
        (assert (forall ((x U)) (and (p x) (p x))))",
        false,
    )
    .unwrap();
    let calls = Rc::new(Cell::new(0));
    let control = CheckControl::with_test_clock(
        &CheckLimits {
            timeout: Some(Duration::from_nanos(1)),
            ..CheckLimits::default()
        },
        {
            let calls = Rc::clone(&calls);
            move || {
                calls.set(calls.get() + 1);
                if calls.get() >= 4 {
                    Duration::from_nanos(1)
                } else {
                    Duration::ZERO
                }
            }
        },
    );
    assert!(matches!(
        Lowering::of_query_controlled(&query.snapshot, &control),
        Err(Incomplete::Stopped(StopReason::TimedOut))
    ));
    assert!(calls.get() >= 4);
    assert_eq!(Lowering::of_query(&query.snapshot).unwrap().atom_count(), 1);
}

#[test]
fn original_lowering_allocation_failure_preserves_memory_stop() {
    use crate::check_control::ResourceKind;
    let arguments = " (p x)".repeat(256);
    let query = read(
        &format!(
            "(declare-sort U 0)(declare-fun p (U) Bool)
        (assert (forall ((x U)) (and {arguments})))"
        ),
        false,
    )
    .unwrap();
    let control = control();
    let result = crate::engine::sat::tests::refusing_allocations_from(4096, || {
        Lowering::of_query_controlled(&query.snapshot, &control)
    });
    assert!(matches!(
        result,
        Err(Incomplete::Stopped(StopReason::ResourceExhausted(
            ResourceKind::Memory
        )))
    ));
    assert_eq!(
        control.poll(),
        Err(StopReason::ResourceExhausted(ResourceKind::Memory))
    );
}

#[test]
fn ground_lowering_observes_stop_during_shared_expansion() {
    use std::cell::Cell;
    use std::rc::Rc;
    use std::time::Duration;
    let mut session = Session::new();
    let mut term = session.bool_const(true).unwrap();
    for _ in 0..20 {
        term = session.construct(Operator::Not, &[term]).unwrap();
    }
    session.assert(term, None).unwrap();
    let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
    let calls = Rc::new(Cell::new(0));
    let control = CheckControl::with_test_clock(
        &CheckLimits {
            timeout: Some(Duration::from_nanos(1)),
            ..CheckLimits::default()
        },
        {
            let calls = Rc::clone(&calls);
            move || {
                calls.set(calls.get() + 1);
                if calls.get() >= 4 {
                    Duration::from_nanos(1)
                } else {
                    Duration::ZERO
                }
            }
        },
    );
    assert!(matches!(
        Lowering::of_query_controlled(&snapshot, &control),
        Err(Incomplete::Stopped(StopReason::TimedOut))
    ));
}

#[test]
fn original_lowering_budget_bounds_shared_expansion() {
    let mut session = Session::new();
    let boolean = session.bool_sort();
    let function = session.declare("f", &[boolean, boolean], boolean).unwrap();
    let yes = session.bool_const(true).unwrap();
    let assertion = session.assert(yes, None).unwrap();
    let seed = session.prepare_query(&[], CheckLimits::default()).unwrap();
    let mut builder = QuantifiedFixtureBuilder::new(&seed).unwrap();
    let mut node = builder
        .ground(Operator::BoolConst(true), boolean, &[])
        .unwrap();
    for _ in 0..8 {
        node = builder
            .ground(Operator::Apply(function), boolean, &[node, node])
            .unwrap();
    }
    builder.assertion(assertion, node).unwrap();
    let snapshot = builder.finish(&control()).unwrap();
    let lowering = Lowering::of_query_with_budget(&snapshot, 511, &control()).unwrap();
    assert_eq!(lowering.roots().len(), 1);
    assert_eq!(
        status(&mut GroundView::new(&snapshot), &lowering),
        CheckStatus::Sat
    );
    let control = control();
    let reason = StopReason::ResourceExhausted(crate::check_control::ResourceKind::Memory);
    assert!(matches!(
        Lowering::of_query_with_budget(&snapshot, 31, &control),
        Err(Incomplete::Stopped(actual)) if actual == reason
    ));
    assert_eq!(control.poll(), Err(reason));
}

fn shared_tree_snapshot(quantified: bool) -> (Session, crate::query::QuerySnapshot) {
    let mut session = Session::new();
    let boolean = session.bool_sort();
    let function = session.declare("f", &[boolean, boolean], boolean).unwrap();
    let mut term = session.bool_const(true).unwrap();
    for _ in 0..18 {
        term = session.apply(function, &[term, term]).unwrap();
    }
    let assertion = session.assert(term, None).unwrap();
    let seed = session.prepare_query(&[], CheckLimits::default()).unwrap();
    let mut builder = QuantifiedFixtureBuilder::new(&seed).unwrap();
    if quantified {
        let mut node = builder
            .ground(Operator::BoolConst(true), boolean, &[])
            .unwrap();
        for _ in 0..18 {
            node = builder
                .ground(Operator::Apply(function), boolean, &[node, node])
                .unwrap();
        }
        let root = builder
            .quantifier(
                &[],
                crate::term::quantified::OriginalKind::Forall,
                &[boolean],
                node,
            )
            .unwrap();
        builder.assertion(assertion, root).unwrap();
    }
    let snapshot = builder.finish(&control()).unwrap();
    (session, snapshot)
}

#[test]
fn default_initial_budget_accepts_shared_tree() {
    let (_session, snapshot) = shared_tree_snapshot(false);
    let lowering = Lowering::of_query_controlled(&snapshot, &control()).unwrap();
    assert_eq!(lowering.roots().len(), 1);
    assert!(matches!(lowering.roots()[0], Formula::Ground { .. }));
    let (_session, snapshot) = shared_tree_snapshot(true);
    let lowering = Lowering::of_query_controlled(&snapshot, &control()).unwrap();
    assert_eq!(lowering.roots().len(), 1);
    assert_eq!(lowering.atom_count(), 1);
    assert!(matches!(lowering.roots()[0], Formula::Atom(_)));
}

#[test]
fn default_formula_copy_accepts_shared_tree() {
    let (_session, snapshot) = shared_tree_snapshot(false);
    let lowering = Lowering::of_query_with_budget(&snapshot, 8 << 20, &control()).unwrap();
    let formula = &lowering.roots()[0];
    assert_eq!(&formula.copy_with(&control()).unwrap(), formula);
}

#[test]
fn default_certificate_budget_accepts_shared_tree() {
    let (_session, snapshot) = shared_tree_snapshot(false);
    let lowering = Lowering::of_query_with_budget(&snapshot, 8 << 20, &control()).unwrap();
    let mut steps = lowering
        .certificate_with(&snapshot, 1 << 34, &control())
        .unwrap();
    assert_eq!(steps.len(), 1);
    let QuantifiedStep::Original(claim) = steps.pop().unwrap() else {
        panic!("the assertion is an original claim")
    };
    let mut todo = vec![&claim.claimed];
    let mut nodes = 0;
    while let Some(node) = todo.pop() {
        nodes += 1;
        if let ClaimNode::Ground { arguments, .. } = node {
            todo.extend(arguments.iter());
        }
    }
    assert_eq!(nodes, 524287);
}

#[test]
fn ground_lowering_budget_bounds_shared_expansion() {
    let mut session = Session::new();
    let boolean = session.bool_sort();
    let function = session.declare("f", &[boolean, boolean], boolean).unwrap();
    let mut term = session.bool_const(true).unwrap();
    for _ in 0..8 {
        term = session.apply(function, &[term, term]).unwrap();
    }
    session.assert(term, None).unwrap();
    let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
    let lowering = Lowering::of_query_with_budget(&snapshot, 511, &control()).unwrap();
    assert_eq!(lowering.roots().len(), 1);
    assert_eq!(
        status(&mut GroundView::new(&snapshot), &lowering),
        CheckStatus::Sat
    );
    let control = control();
    let reason = StopReason::ResourceExhausted(crate::check_control::ResourceKind::Memory);
    assert!(matches!(
        Lowering::of_query_with_budget(&snapshot, 31, &control),
        Err(Incomplete::Stopped(actual)) if actual == reason
    ));
    assert_eq!(control.poll(), Err(reason));
}

fn shared_tree_snapshot_n(depth: usize) -> (Session, crate::query::QuerySnapshot) {
    let mut session = Session::new();
    let boolean = session.bool_sort();
    let function = session.declare("f", &[boolean, boolean], boolean).unwrap();
    let mut term = session.bool_const(true).unwrap();
    for _ in 0..depth {
        term = session.apply(function, &[term, term]).unwrap();
    }
    let assertion = session.assert(term, None).unwrap();
    let seed = session.prepare_query(&[], CheckLimits::default()).unwrap();
    let mut builder = QuantifiedFixtureBuilder::new(&seed).unwrap();
    let mut node = builder
        .ground(Operator::BoolConst(true), boolean, &[])
        .unwrap();
    for _ in 0..depth {
        node = builder
            .ground(Operator::Apply(function), boolean, &[node, node])
            .unwrap();
    }
    builder.assertion(assertion, node).unwrap();
    let snapshot = builder.finish(&control()).unwrap();
    (session, snapshot)
}

fn captured_root(
    snapshot: &crate::query::QuerySnapshot,
) -> crate::term::quantified::OriginalFormulaRef {
    let view = snapshot.original_view().unwrap();
    view.assertions().next().unwrap().root
}

#[test]
fn preflight_counts_occurrence_cost_and_height_of_a_shared_dag() {
    let (_session, snapshot) = shared_tree_snapshot(false);
    let preflight = super::preflight(&snapshot, captured_root(&snapshot), &control()).unwrap();
    assert_eq!(preflight.cost, 2usize.pow(19) - 1);
    assert_eq!(preflight.height, 19);
    assert!(preflight.fits());
    assert!(!preflight.may_help());
}

#[test]
fn preflight_counts_a_shared_dag_and_its_forall_once_per_occurrence() {
    let (_session, snapshot) = shared_tree_snapshot(true);
    let preflight = super::preflight(&snapshot, captured_root(&snapshot), &control()).unwrap();
    assert_eq!(preflight.cost, 2usize.pow(19));
    assert_eq!(preflight.height, 20);
    assert!(preflight.fits());
}

#[test]
fn preflight_saturates_occurrence_cost_at_cap_plus_one() {
    let (_session, snapshot) = shared_tree_snapshot_n(23);
    let preflight = super::preflight(&snapshot, captured_root(&snapshot), &control()).unwrap();
    assert_eq!(preflight.cost, super::MAX_OWNED_NODES + 1);
    assert_eq!(preflight.height, 24);
    assert!(!preflight.fits());
    assert!(preflight.may_help());
}

#[test]
fn preflight_counts_a_captured_ground_dag_once_per_occurrence() {
    let mut session = Session::new();
    let boolean = session.bool_sort();
    let function = session.declare("f", &[boolean, boolean], boolean).unwrap();
    let mut term = session.bool_const(true).unwrap();
    for _ in 0..18 {
        term = session.apply(function, &[term, term]).unwrap();
    }
    session.assert(term, None).unwrap();
    let seed = session.prepare_query(&[], CheckLimits::default()).unwrap();
    let snapshot = QuantifiedFixtureBuilder::new(&seed)
        .unwrap()
        .finish(&control())
        .unwrap();
    let preflight = super::preflight(&snapshot, captured_root(&snapshot), &control()).unwrap();
    assert_eq!(preflight.cost, 2usize.pow(19) - 1);
    assert_eq!(preflight.height, 19);
    assert!(preflight.fits());
}

#[test]
fn preflight_exists_costs_three() {
    let mut session = Session::new();
    let boolean = session.bool_sort();
    let predicate = session.declare("p", &[boolean], boolean).unwrap();
    let yes = session.bool_const(true).unwrap();
    let assertion = session.assert(yes, None).unwrap();
    let seed = session.prepare_query(&[], CheckLimits::default()).unwrap();
    let mut builder = QuantifiedFixtureBuilder::new(&seed).unwrap();
    let x = builder.bound(&[boolean], 0).unwrap();
    let body = builder
        .ground(Operator::Apply(predicate), boolean, &[x])
        .unwrap();
    let root = builder
        .quantifier(
            &[],
            crate::term::quantified::OriginalKind::Exists,
            &[boolean],
            body,
        )
        .unwrap();
    builder.assertion(assertion, root).unwrap();
    let snapshot = builder.finish(&control()).unwrap();
    let preflight = super::preflight(&snapshot, captured_root(&snapshot), &control()).unwrap();
    assert_eq!(preflight.cost, 5);
    assert_eq!(preflight.height, 3);
    assert!(preflight.fits());
}

#[test]
fn preflight_refuses_a_chain_deeper_than_the_walk() {
    let build = |depth: usize| {
        let mut session = Session::new();
        let boolean = session.bool_sort();
        let p = session.declare("p", &[], boolean).unwrap();
        let yes = session.bool_const(true).unwrap();
        let assertion = session.assert(yes, None).unwrap();
        let seed = session.prepare_query(&[], CheckLimits::default()).unwrap();
        let mut builder = QuantifiedFixtureBuilder::new(&seed).unwrap();
        let mut node = builder.ground(Operator::Apply(p), boolean, &[]).unwrap();
        for _ in 0..depth {
            node = builder.ground(Operator::Not, boolean, &[node]).unwrap();
        }
        builder.assertion(assertion, node).unwrap();
        builder.finish(&control()).unwrap()
    };
    let snapshot = build(super::MAX_DEPTH - 1);
    let preflight = super::preflight(&snapshot, captured_root(&snapshot), &control()).unwrap();
    assert_eq!(preflight.height, super::MAX_DEPTH);
    assert!(preflight.fits());
    let snapshot = build(super::MAX_DEPTH + 1);
    assert_eq!(
        super::preflight(&snapshot, captured_root(&snapshot), &control()),
        Err(Incomplete::Depth)
    );
}

#[test]
fn preflight_memo_hit_preserves_the_depth_limit() {
    let mut session = Session::new();
    let boolean = session.bool_sort();
    let yes = session.bool_const(true).unwrap();
    let assertion = session.assert(yes, None).unwrap();
    let seed = session.prepare_query(&[], CheckLimits::default()).unwrap();
    let mut builder = QuantifiedFixtureBuilder::new(&seed).unwrap();
    let mut shared = builder
        .ground(Operator::BoolConst(true), boolean, &[])
        .unwrap();
    for _ in 0..300 {
        shared = builder.ground(Operator::Not, boolean, &[shared]).unwrap();
    }
    let mut deep = shared;
    for _ in 0..300 {
        deep = builder.ground(Operator::Not, boolean, &[deep]).unwrap();
    }
    let root = builder
        .ground(Operator::And, boolean, &[shared, deep])
        .unwrap();
    builder.assertion(assertion, root).unwrap();
    let snapshot = builder.finish(&control()).unwrap();
    assert_eq!(
        super::preflight(&snapshot, captured_root(&snapshot), &control()),
        Err(Incomplete::Depth)
    );
}

#[test]
fn preflight_query_counts_assumptions_after_shared_roots() {
    let mut session = Session::new();
    let boolean = session.bool_sort();
    let function = session.declare("f", &[boolean, boolean], boolean).unwrap();
    let symbol = session.declare("a", &[], boolean).unwrap();
    let assumption = session.apply(symbol, &[]).unwrap();
    let yes = session.bool_const(true).unwrap();
    let first = session.assert(yes, None).unwrap();
    let second = session.assert(yes, None).unwrap();
    let seed = session
        .prepare_query(&[assumption], CheckLimits::default())
        .unwrap();
    let mut builder = QuantifiedFixtureBuilder::new(&seed).unwrap();
    let leaf = builder
        .ground(Operator::BoolConst(true), boolean, &[])
        .unwrap();
    let mut shared = leaf;
    for _ in 0..22 {
        shared = builder
            .ground(Operator::Apply(function), boolean, &[shared, shared])
            .unwrap();
    }
    let atom = builder
        .ground(Operator::Apply(symbol), boolean, &[])
        .unwrap();
    builder.assertion(first, shared).unwrap();
    builder.assertion(second, leaf).unwrap();
    builder.assumption(0, atom, atom, false).unwrap();
    let snapshot = builder.finish(&control()).unwrap();
    let aggregate = super::preflight_query(&snapshot, &control()).unwrap();
    assert_eq!(aggregate.cost, super::MAX_OWNED_NODES + 1);
    assert!(aggregate.may_help());
}

#[test]
fn initial_lowering_budget_is_shared_across_roots_and_assumptions() {
    let mut session = Session::new();
    let yes = session.bool_const(true).unwrap();
    let declaration = session.declare("p", &[], session.bool_sort()).unwrap();
    let atom = session.apply(declaration, &[]).unwrap();
    let no = session.construct(Operator::Not, &[atom]).unwrap();
    session.assert(no, None).unwrap();
    session.assert(yes, None).unwrap();
    let snapshot = session
        .prepare_query(&[atom], CheckLimits::default())
        .unwrap();
    let lowering = Lowering::of_query_with_budget(&snapshot, 4, &control()).unwrap();
    assert_eq!(lowering.roots().len(), 3);
    assert_eq!(
        status(&mut GroundView::new(&snapshot), &lowering),
        CheckStatus::Unsat
    );
    let control = control();
    let reason = StopReason::ResourceExhausted(crate::check_control::ResourceKind::Memory);
    assert!(matches!(
        Lowering::of_query_with_budget(&snapshot, 3, &control),
        Err(Incomplete::Stopped(actual)) if actual == reason
    ));
    assert_eq!(control.poll(), Err(reason));
}

#[test]
fn existential_lowering_budget_counts_owned_negations() {
    let query = read("(assert (exists ((x Bool)) true))", false).unwrap();
    let lowering = Lowering::of_query_with_budget(&query.snapshot, 4, &control()).unwrap();
    assert_eq!(lowering.roots().len(), 1);
    assert_eq!(lowering.atom_count(), 1);
    let control = control();
    let reason = StopReason::ResourceExhausted(crate::check_control::ResourceKind::Memory);
    assert!(matches!(
        Lowering::of_query_with_budget(&query.snapshot, 3, &control),
        Err(Incomplete::Stopped(actual)) if actual == reason
    ));
    assert_eq!(control.poll(), Err(reason));
}

fn allocation_formulas() -> (Session, Lowering, Formula) {
    let mut session = Session::new();
    let sort = session.declare_sort("U").unwrap();
    let function = session.declare("f", &vec![sort; 4096], sort).unwrap();
    let wide = Formula::Ground {
        operator: Operator::Apply(function),
        sort,
        arguments: vec![Formula::Witness { symbol: 0, sort }; 4096].into(),
    };
    let lowering = Lowering {
        observed_candidates: false,
        bool_sort: session.bool_sort(),
        atoms: vec![],
        index: Default::default(),
        witnesses: vec![sort],
        roots: vec![],
        lemmas: vec![],
        sources: vec![],
        instances: 0,
        lemma_budget: usize::MAX,
    };
    (session, lowering, wide)
}

fn assert_certificate_allocation_stop(
    lowering: &Lowering,
    snapshot: &crate::query::QuerySnapshot,
    refused_from: usize,
) {
    let control = control();
    let result = crate::engine::sat::tests::refusing_allocations_from(refused_from, || {
        lowering.certificate_with(snapshot, 1 << 34, &control)
    });
    let reason = StopReason::ResourceExhausted(crate::check_control::ResourceKind::Memory);
    assert!(matches!(result, Err(Incomplete::Stopped(actual)) if actual == reason));
    assert_eq!(control.poll(), Err(reason));
}

fn certificate_allocation_lowering() -> (Session, Lowering, Formula) {
    let (session, mut lowering, wide) = allocation_formulas();
    let sort = lowering.witnesses[0];
    lowering.atoms.push(super::AtomEntry {
        binders: vec![sort].into(),
        body: Formula::Ground {
            operator: Operator::BoolConst(true),
            sort: session.bool_sort(),
            arguments: Box::new([]),
        },
        skolemized: false,
        instances: Default::default(),
        triggers: None,
    });
    lowering.lemmas.push(Formula::Atom(super::AtomId(0)));
    lowering.sources.push(super::LemmaSource {
        atom: super::AtomId(0),
        tuple: Box::new([]),
        skolem: false,
    });
    (session, lowering, wide)
}

#[test]
fn allocation_certificate_original_returns_memory_stop() {
    let arguments = " (p x)".repeat(4096);
    let query = read(
        &format!(
            "(declare-sort U 0)(declare-fun p (U) Bool)
        (assert (forall ((x U)) (and {arguments})))"
        ),
        false,
    )
    .unwrap();
    let lowering = Lowering::of_query(&query.snapshot).unwrap();
    assert_certificate_allocation_stop(&lowering, &query.snapshot, 4096);
}

#[test]
fn allocation_certificate_ground_returns_memory_stop() {
    let mut session = Session::new();
    let boolean = session.bool_sort();
    let function = session.declare("p", &vec![boolean; 4096], boolean).unwrap();
    let yes = session.bool_const(true).unwrap();
    let term = session.apply(function, &vec![yes; 4096]).unwrap();
    session.assert(term, None).unwrap();
    let seed = session.prepare_query(&[], CheckLimits::default()).unwrap();
    let snapshot = QuantifiedFixtureBuilder::new(&seed)
        .unwrap()
        .finish(&control())
        .unwrap();
    let lowering = Lowering::of_query(&snapshot).unwrap();
    assert_certificate_allocation_stop(&lowering, &snapshot, 4096);
}

#[test]
fn allocation_certificate_claim_returns_memory_stop() {
    let (mut session, mut lowering, wide) = certificate_allocation_lowering();
    lowering.lemmas[0] = Formula::Ground {
        operator: Operator::Equal,
        sort: session.bool_sort(),
        arguments: vec![wide.clone(), wide].into(),
    };
    let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
    assert_certificate_allocation_stop(&lowering, &snapshot, 4096);
}

#[test]
fn allocation_certificate_binders_returns_memory_stop() {
    let (mut session, mut lowering, _) = certificate_allocation_lowering();
    lowering.atoms[0].binders = vec![lowering.witnesses[0]; 4096].into();
    let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
    assert_certificate_allocation_stop(&lowering, &snapshot, 4096);
}

#[test]
fn allocation_certificate_tuple_returns_memory_stop() {
    let (mut session, mut lowering, _) = certificate_allocation_lowering();
    lowering.atoms[0].binders = vec![lowering.witnesses[0]; 4096].into();
    lowering.sources[0].tuple = vec![
        Formula::Witness {
            symbol: 0,
            sort: lowering.witnesses[0],
        };
        4096
    ]
    .into();
    let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
    assert_certificate_allocation_stop(&lowering, &snapshot, 65536);
}

#[test]
fn allocation_certificate_steps_returns_memory_stop() {
    let (mut session, mut lowering, _) = certificate_allocation_lowering();
    for _ in 1..256 {
        lowering.lemmas.push(Formula::Atom(super::AtomId(0)));
        lowering.sources.push(super::LemmaSource {
            atom: super::AtomId(0),
            tuple: Box::new([]),
            skolem: false,
        });
    }
    let snapshot = session.prepare_query(&[], CheckLimits::default()).unwrap();
    assert_certificate_allocation_stop(&lowering, &snapshot, 4096);
}

#[test]
fn certificate_observes_cancellation_and_preserves_steps() {
    let query = read(fixture!("check-instance-unsat.smt2"), false).unwrap();
    let mut lowering = Lowering::of_query(&query.snapshot).unwrap();
    lowering.saturate(1, 10, &control()).unwrap();
    let steps = lowering
        .certificate_with(&query.snapshot, 1 << 34, &control())
        .unwrap();
    assert_eq!(
        steps.len(),
        lowering.certificate(&query.snapshot).unwrap().len()
    );
    assert!(matches!(
        check_refutation(&query.snapshot, steps, &control()),
        LoopOutcome::Unsat(_)
    ));
    let cancellation = CancellationToken::new();
    cancellation.cancel();
    let control = CheckControl::new(&CheckLimits {
        cancellation: Some(cancellation),
        ..CheckLimits::default()
    });
    assert!(matches!(
        lowering.certificate_with(&query.snapshot, 1 << 34, &control),
        Err(Incomplete::Stopped(StopReason::Cancelled))
    ));
}

#[test]
fn formula_copy_budget_bounds_growth_and_preserves_small_values() {
    let session = Session::new();
    let boolean = session.bool_sort();
    let value = |value| Formula::Ground {
        operator: Operator::BoolConst(value),
        sort: boolean,
        arguments: Box::new([]),
    };
    let formula = Formula::Ground {
        operator: Operator::And,
        sort: boolean,
        arguments: vec![value(true), value(false)].into(),
    };
    assert_eq!(formula.copy_with_budget(3, &control()).unwrap(), formula);
    let control = control();
    let reason = StopReason::ResourceExhausted(crate::check_control::ResourceKind::Memory);
    assert_eq!(
        formula.copy_with_budget(2, &control),
        Err(Incomplete::Stopped(reason))
    );
    assert_eq!(control.poll(), Err(reason));
    let empty = CheckControl::new(&CheckLimits::default());
    assert_eq!(
        formula.copy_with_budget(0, &empty),
        Err(Incomplete::Stopped(reason))
    );
    assert_eq!(empty.poll(), Err(reason));
}

#[test]
fn controlled_steps_preserve_certificate_stop() {
    let query = read(fixture!("check-instance-unsat.smt2"), false).unwrap();
    let solve = QuantifiedSolve::new(&query.snapshot, LoopBudget::default()).unwrap();
    let cancellation = CancellationToken::new();
    cancellation.cancel();
    let control = CheckControl::new(&CheckLimits {
        cancellation: Some(cancellation),
        ..CheckLimits::default()
    });
    assert!(matches!(
        solve.steps_with(&control),
        Err(LoopOutcome::Stopped(StopReason::Cancelled))
    ));
}

#[test]
fn witness_replacement_shares_the_owned_budget_and_preserves_bound_indices() {
    let session = Session::new();
    let boolean = session.bool_sort();
    let witness = Formula::Witness {
        symbol: 4,
        sort: boolean,
    };
    let replacement = Formula::Ground {
        operator: Operator::Not,
        sort: boolean,
        arguments: vec![Formula::Bound {
            index: 0,
            sort: boolean,
        }]
        .into(),
    };
    let formula = Formula::Forall {
        binders: vec![boolean].into(),
        body: Box::new(Formula::Ground {
            operator: Operator::And,
            sort: boolean,
            arguments: vec![witness.clone(), witness].into(),
        }),
    };
    let expected = Formula::Forall {
        binders: vec![boolean].into(),
        body: Box::new(Formula::Ground {
            operator: Operator::And,
            sort: boolean,
            arguments: vec![replacement.clone(), replacement.clone()].into(),
        }),
    };
    assert_eq!(
        formula
            .replace_witness_with_budget(4, &replacement, 6, &control())
            .unwrap(),
        expected
    );
    let stopped = control();
    let reason = StopReason::ResourceExhausted(crate::check_control::ResourceKind::Memory);
    assert_eq!(
        formula.replace_witness_with_budget(4, &replacement, 5, &stopped),
        Err(Incomplete::Stopped(reason))
    );
    assert_eq!(stopped.poll(), Err(reason));
}

#[test]
fn witness_replacement_preserves_allocation_and_cancellation_stops() {
    let (session, _, wide) = allocation_formulas();
    let witness = Formula::Witness {
        symbol: 4,
        sort: session.bool_sort(),
    };
    let stopped = control();
    let result = crate::check_control::test_allocations::refusing_allocations_from(4096, || {
        witness.replace_witness_with(4, &wide, &stopped)
    });
    let reason = StopReason::ResourceExhausted(crate::check_control::ResourceKind::Memory);
    assert_eq!(result, Err(Incomplete::Stopped(reason)));
    assert_eq!(stopped.poll(), Err(reason));
    let cancellation = CancellationToken::new();
    cancellation.cancel();
    let stopped = CheckControl::new(&CheckLimits {
        cancellation: Some(cancellation),
        ..Default::default()
    });
    assert_eq!(
        witness.replace_witness_with(4, &wide, &stopped),
        Err(Incomplete::Stopped(StopReason::Cancelled))
    );
}

#[test]
fn allocation_ground_collection_returns_memory_stop() {
    let (session, mut lowering, wide) = allocation_formulas();
    lowering.roots.push(Formula::Ground {
        operator: Operator::Equal,
        sort: session.bool_sort(),
        arguments: vec![wide.clone(), wide].into(),
    });
    let control = control();
    let result = crate::engine::sat::tests::refusing_allocations_from(4096, || {
        lowering.ground_terms_with(&control)
    });
    let reason = StopReason::ResourceExhausted(crate::check_control::ResourceKind::Memory);
    assert_eq!(result, Err(Incomplete::Stopped(reason)));
    assert_eq!(control.poll(), Err(reason));
}

#[test]
fn allocation_abstraction_returns_memory_stop() {
    let (session, mut lowering, wide) = allocation_formulas();
    let sort = lowering.witnesses[0];
    let formula = Formula::Forall {
        binders: vec![sort].into(),
        body: Box::new(Formula::Ground {
            operator: Operator::Equal,
            sort: session.bool_sort(),
            arguments: vec![wide, Formula::Bound { index: 0, sort }].into(),
        }),
    };
    let control = control();
    let result = crate::engine::sat::tests::refusing_allocations_from(4096, || {
        lowering.abstracted_with(formula, 0, &control)
    });
    let reason = StopReason::ResourceExhausted(crate::check_control::ResourceKind::Memory);
    assert_eq!(result, Err(Incomplete::Stopped(reason)));
    assert_eq!(control.poll(), Err(reason));
    assert!(lowering.atoms.is_empty());
    assert!(lowering.index.is_empty());
}

#[test]
fn allocation_substitution_returns_memory_stop() {
    let (_session, lowering, wide) = allocation_formulas();
    let body = Formula::Bound {
        index: 0,
        sort: lowering.witnesses[0],
    };
    let tuple = [wide];
    let control = control();
    let result = crate::engine::sat::tests::refusing_allocations_from(4096, || {
        super::substitute_with(&body, &tuple, 0, 0, &control)
    });
    let reason = StopReason::ResourceExhausted(crate::check_control::ResourceKind::Memory);
    assert_eq!(result, Err(Incomplete::Stopped(reason)));
    assert_eq!(control.poll(), Err(reason));
}

#[test]
fn ground_term_prefixes_match_unbounded_order() {
    let (mut session, mut lowering, _) = allocation_formulas();
    let u = lowering.witnesses[0];
    let v = session.declare_sort("V").unwrap();
    let absent = session.declare_sort("Absent").unwrap();
    let boolean = session.bool_sort();
    let witness = |symbol, sort| Formula::Witness { symbol, sort };
    let equality = |symbol, sort| Formula::Ground {
        operator: Operator::Equal,
        sort: boolean,
        arguments: vec![witness(symbol, sort), witness(symbol, sort)].into(),
    };
    lowering.witnesses = (0..14)
        .map(|symbol| if symbol >= 10 { v } else { u })
        .collect();
    lowering.roots = vec![
        equality(0, u),
        equality(0, u),
        Formula::Ground {
            operator: Operator::And,
            sort: boolean,
            arguments: vec![equality(1, u), equality(10, v)].into(),
        },
        equality(2, u),
        Formula::Forall {
            binders: vec![u].into(),
            body: Box::new(Formula::Ground {
                operator: Operator::Equal,
                sort: boolean,
                arguments: vec![Formula::Bound { index: 0, sort: u }, witness(3, u)].into(),
            }),
        },
        equality(11, v),
        equality(12, v),
        equality(4, u),
        equality(13, v),
    ];
    let all = lowering.ground_terms_with(&control()).unwrap();
    assert_eq!(
        all[&u],
        (0..5).map(|symbol| witness(symbol, u)).collect::<Vec<_>>()
    );
    for limit in [0, 1, 2, 3, 32] {
        let actual = lowering
            .ground_term_prefixes_with(&[v, u, boolean, u, absent], limit, &control())
            .unwrap();
        let expected: std::collections::HashMap<_, _> = all
            .iter()
            .filter_map(|(&sort, terms)| {
                let prefix: Vec<_> = terms.iter().take(limit).cloned().collect();
                (!prefix.is_empty()).then_some((sort, prefix))
            })
            .collect();
        assert_eq!(actual, expected);
    }
    let only_v = lowering
        .ground_term_prefixes_with(&[v], 2, &control())
        .unwrap();
    assert_eq!(only_v.len(), 1);
    assert_eq!(only_v[&v], vec![witness(10, v), witness(11, v)]);
}

#[test]
fn ground_term_prefixes_stop_before_unused_copy() {
    let (session, mut lowering, wide) = allocation_formulas();
    let sort = lowering.witnesses[0];
    lowering.witnesses = vec![sort; 32];
    lowering.roots = (0..32)
        .map(|symbol| Formula::Ground {
            operator: Operator::Equal,
            sort: session.bool_sort(),
            arguments: vec![
                Formula::Witness { symbol, sort },
                Formula::Witness { symbol, sort },
            ]
            .into(),
        })
        .collect();
    lowering.roots.push(Formula::Ground {
        operator: Operator::Equal,
        sort: session.bool_sort(),
        arguments: vec![wide, Formula::Witness { symbol: 0, sort }].into(),
    });
    let control = control();
    let result = crate::engine::sat::tests::refusing_allocations_from(4096, || {
        lowering.ground_term_prefixes_with(&[sort], 32, &control)
    });
    let terms = result.unwrap();
    assert_eq!(terms.len(), 1);
    assert_eq!(
        terms[&sort],
        (0..32)
            .map(|symbol| Formula::Witness { symbol, sort })
            .collect::<Vec<_>>()
    );
    assert_eq!(control.poll(), Ok(()));
}

#[test]
fn ground_term_prefixes_empty_requests_do_not_copy() {
    let (session, mut lowering, wide) = allocation_formulas();
    let sort = lowering.witnesses[0];
    lowering.roots.push(Formula::Ground {
        operator: Operator::Equal,
        sort: session.bool_sort(),
        arguments: vec![wide, Formula::Witness { symbol: 0, sort }].into(),
    });
    for (sorts, limit) in [(&[][..], 32), (&[sort][..], 0)] {
        let control = control();
        let result = crate::engine::sat::tests::refusing_allocations_from(4096, || {
            lowering.ground_term_prefixes_with(sorts, limit, &control)
        });
        assert_eq!(result, Ok(Default::default()));
        assert_eq!(control.poll(), Ok(()));
    }
}

#[test]
fn ground_term_prefixes_preserve_cancellation() {
    let (_session, lowering, _) = allocation_formulas();
    let (token, control) = cancellable();
    token.cancel();
    assert_eq!(
        lowering.ground_term_prefixes_with(&[], 0, &control),
        Err(Incomplete::Stopped(StopReason::Cancelled))
    );
}

#[test]
fn closed_trigger_matching_refutes_without_eager_witnesses() {
    let source = "(declare-sort U 0)(declare-fun a () U)(declare-fun f (U) U)
        (declare-fun p (U) Bool)
        (assert (forall ((x U)) (p (f x))))
        (assert (not (p (f a))))";
    let query = read(source, false).unwrap();
    let mut lowering = Lowering::of_query(&query.snapshot).unwrap();
    assert_eq!(lowering.match_closed_triggers(100, &control()), Ok(1));
    assert!(lowering.witness_sorts().is_empty());
    assert_eq!(lowering.lemmas().len(), 1);
    assert_eq!(solve(&query, &lowering), CheckStatus::Unsat);
    assert_eq!(lowering.match_closed_triggers(100, &control()), Ok(0));
}

#[test]
fn closed_trigger_matching_does_not_assume_an_inactive_quantifier() {
    let source = "(declare-sort U 0)(declare-fun a () U)(declare-fun f (U) U)
        (declare-fun p (U) Bool)(declare-fun b () Bool)
        (assert (or b (forall ((x U)) (p (f x)))))
        (assert b)(assert (not (p (f a))))";
    let query = read(source, false).unwrap();
    let mut lowering = Lowering::of_query(&query.snapshot).unwrap();
    assert_eq!(lowering.match_closed_triggers(100, &control()), Ok(1));
    assert!(lowering.witness_sorts().is_empty());
    assert_eq!(solve(&query, &lowering), CheckStatus::Sat);
}

#[test]
fn closed_trigger_matching_keeps_budgeted_progress_and_cancellation() {
    let source = "(declare-sort U 0)(declare-fun a () U)(declare-fun b () U)
        (declare-fun f (U) U)(declare-fun p (U) Bool)
        (assert (forall ((x U)) (p (f x))))
        (assert (not (p (f a))))(assert (not (p (f b))))";
    let query = read(source, false).unwrap();
    let mut lowering = Lowering::of_query(&query.snapshot).unwrap();
    assert_eq!(
        lowering.match_closed_triggers(1, &control()),
        Err(Incomplete::Budget)
    );
    assert!(lowering.witness_sorts().is_empty());
    assert!(lowering.lemmas().len() <= 1);
    let token = crate::query::CancellationToken::new();
    token.cancel();
    let stopped = CheckControl::new(&CheckLimits {
        cancellation: Some(token),
        ..CheckLimits::default()
    });
    assert!(matches!(
        lowering.match_closed_triggers(100, &stopped),
        Err(Incomplete::Stopped(_))
    ));
}

#[test]
fn constructor_trigger_matching_selects_nested_heads_and_checked_instances() {
    let query = read(
        "(declare-sort U 0)(declare-fun a () U)(declare-fun b () U)
         (declare-fun c (U) U)(declare-fun f (U U) U)
         (declare-fun p (U) Bool)(declare-fun h (U) U)(declare-fun q (U) Bool)
         (assert (forall ((x U)(y U)) (p (f (c x) y))))
         (assert (not (p (f (c a) b))))
         (assert (forall ((x U)) (q (h x))))(assert (q (h a)))",
        false,
    )
    .unwrap();
    let mut lowering = Lowering::of_query(&query.snapshot).unwrap();
    let heads = [query.declarations["c"]];
    assert_eq!(
        lowering.match_constructor_triggers(&heads, 100, &control()),
        Ok(2)
    );
    assert_eq!(lowering.instances, 2);
    assert!(matches!(
        check_refutation(&query.snapshot, lowering.certificate(&query.snapshot).unwrap(), &control()),
        LoopOutcome::Unsat(receipt) if receipt.refutes(&query.snapshot)
    ));
    assert_eq!(
        lowering.match_constructor_triggers(&heads, 100, &control()),
        Ok(0)
    );
}

#[test]
fn constructor_trigger_hints_do_not_activate_an_inactive_quantifier() {
    let query = read(
        "(declare-sort U 0)(declare-fun a () U)(declare-fun c (U) U)
         (declare-fun p (U) Bool)(declare-fun enabled () Bool)
         (assert (or enabled (forall ((x U)) (p (c x)))))
         (assert enabled)(assert (not (p (c a))))",
        false,
    )
    .unwrap();
    let mut lowering = Lowering::of_query(&query.snapshot).unwrap();
    assert!(
        lowering
            .match_constructor_triggers(&[query.declarations["c"]], 100, &control())
            .unwrap()
            > 0
    );
    assert_eq!(solve(&query, &lowering), CheckStatus::Sat);
    assert!(!matches!(
        check_refutation(
            &query.snapshot,
            lowering.certificate(&query.snapshot).unwrap(),
            &control()
        ),
        LoopOutcome::Unsat(_)
    ));
}

#[test]
fn constructor_trigger_matching_retains_limits_and_partial_progress() {
    let query = read(
        "(declare-sort U 0)(declare-fun a () U)(declare-fun b () U)
         (declare-fun f (U) U)(declare-fun g (U) U)(declare-fun p (U) Bool)
         (assert (forall ((x U)) (p (f x))))
         (assert (forall ((x U)) (p (g x))))
         (assert (p (f a)))(assert (p (g a)))(assert (p (g b)))",
        false,
    )
    .unwrap();
    let heads = [query.declarations["f"], query.declarations["g"]];
    let mut lowering = Lowering::of_query(&query.snapshot).unwrap();
    assert_eq!(
        lowering.match_constructor_triggers(&[], 100, &control()),
        Ok(0)
    );
    assert_eq!(
        lowering.match_constructor_triggers(&heads, 0, &control()),
        Ok(0)
    );
    assert!(lowering.lemmas().is_empty());
    assert_eq!(
        lowering.match_constructor_triggers(&heads, 3, &control()),
        Err(Incomplete::Budget)
    );
    assert_eq!(lowering.instances, 3);
    assert!(
        lowering
            .match_constructor_triggers(&heads, 100, &control())
            .unwrap()
            > 0
    );
    let (token, stopped) = cancellable();
    token.cancel();
    assert_eq!(
        lowering.match_constructor_triggers(&[], 100, &stopped),
        Err(Incomplete::Stopped(StopReason::Cancelled))
    );

    let mut lowering = Lowering::of_query(&query.snapshot).unwrap();
    let allocation_control = control();
    let failed = crate::engine::sat::tests::refusing_allocations_from(1, || {
        lowering.match_constructor_triggers(&heads, 100, &allocation_control)
    });
    assert!(matches!(
        failed,
        Err(Incomplete::Stopped(StopReason::ResourceExhausted(
            crate::check_control::ResourceKind::Memory
        )))
    ));
}

#[test]
fn constructor_trigger_batch_reaches_ground_search_before_conflict_guidance() {
    let query = read(
        "(declare-sort U 0)(declare-fun a () U)(declare-fun c (U) U)
         (declare-fun p (U) Bool)
         (assert (forall ((x U)) (p (c x))))
         (assert (not (p (c a))))",
        false,
    )
    .unwrap();
    let mut solve = QuantifiedSolve::new(
        &query.snapshot,
        LoopBudget {
            rounds: 1,
            lemmas: 100,
        },
    )
    .unwrap();
    solve.prefer_constructor_triggers(vec![query.declarations["c"]]);
    assert!(matches!(solve.round(&control()), Ok(false)));
    assert!(matches!(solve.round(&control()), Ok(true)));
    assert_eq!(solve.lowering().instances, 2);
    assert_eq!(solve.rounds(), 2);
    assert!(matches!(
        check_refutation(&query.snapshot, solve.steps().unwrap(), &control()),
        LoopOutcome::Unsat(receipt) if receipt.refutes(&query.snapshot)
    ));
}
