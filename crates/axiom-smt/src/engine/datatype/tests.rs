use std::rc::Rc;

use crate::check_control::CheckControl;
use crate::query::{CancellationToken, CheckLimits};

use super::{solve_str, solve_str_with_control};

const NAT: &str = "(declare-datatype N ((z) (s (p N))))";
const ENUM: &str = "(declare-datatype E ((a) (b)))";

pub(super) fn source(declarations: &str, assertions: &str) -> String {
    format!("(set-logic QF_UFDT)\n{declarations}\n{assertions}\n(check-sat)\n")
}

pub(super) fn expect(source: &str, status: &str) -> super::Run {
    let run = solve_str(source).unwrap_or_else(|reason| panic!("{reason}\n{source}"));
    assert_eq!(run.status, status, "{:?}\n{source}", run.reason);
    if status == "unsat" {
        assert!(run.checked_steps > 0, "UNSAT consumed no checked step");
    }
    run
}

#[test]
fn congruence_constructor() {
    expect(
        &source(
            NAT,
            "(declare-const x N)(declare-const y N)(assert (= x y))(assert (distinct (s x) (s y)))",
        ),
        "unsat",
    );
}

#[test]
fn distinct_constructor_clash() {
    expect(&source(NAT, "(assert (= z (s z)))"), "unsat");
}

#[test]
fn injectivity_unary() {
    expect(
        &source(
            NAT,
            "(declare-const x N)(declare-const y N)(assert (= (s x) (s y)))(assert (distinct x y))",
        ),
        "unsat",
    );
}

#[test]
fn injectivity_first_field() {
    let declarations = format!("{NAT}(declare-datatype P ((pair (left N) (right N))))");
    expect(&source(&declarations, "(declare-const x N)(declare-const y N)(assert (= (pair x z) (pair y z)))(assert (distinct x y))"), "unsat");
}

#[test]
fn injectivity_second_field() {
    let declarations = format!("{NAT}(declare-datatype P ((pair (left N) (right N))))");
    expect(&source(&declarations, "(declare-const x N)(declare-const y N)(assert (= (pair z x) (pair z y)))(assert (distinct x y))"), "unsat");
}

#[test]
fn matching_projection() {
    expect(&source(NAT, "(assert (distinct (p (s z)) z))"), "unsat");
}

#[test]
fn projection_after_alias() {
    expect(&source(NAT, "(declare-const x N)(declare-const y N)(assert (= x y))(assert (= y (s z)))(assert (distinct (p x) z))"), "unsat");
}

#[test]
fn wrong_selector_observed_value() {
    expect(&source(NAT, "(assert (= (p z) (s z)))"), "sat");
}

#[test]
fn wrong_selector_congruence() {
    expect(
        &source(
            NAT,
            "(declare-const x N)(declare-const y N)(assert (= x y))(assert (distinct (p x) (p y)))",
        ),
        "unsat",
    );
}

#[test]
fn tester_ground_positive() {
    expect(&source(NAT, "(assert ((_ is z) (s z)))"), "unsat");
}

#[test]
fn tester_ground_negative() {
    expect(&source(NAT, "(assert (not ((_ is s) (s z))))"), "unsat");
}

#[test]
fn tester_unique() {
    expect(
        &source(
            NAT,
            "(declare-const x N)(assert ((_ is z) x))(assert ((_ is s) x))",
        ),
        "unsat",
    );
}

#[test]
fn tester_exhaustion() {
    expect(
        &source(
            NAT,
            "(declare-const x N)(assert (not ((_ is z) x)))(assert (not ((_ is s) x)))",
        ),
        "unsat",
    );
}

#[test]
fn tester_reconstruction() {
    expect(
        &source(
            NAT,
            "(declare-const x N)(assert ((_ is s) x))(assert (distinct x (s (p x))))",
        ),
        "unsat",
    );
}

#[test]
fn tester_last_constructor() {
    expect(
        &source(
            NAT,
            "(declare-const x N)(assert (not ((_ is z) x)))(assert (distinct x (s (p x))))",
        ),
        "unsat",
    );
}

#[test]
fn finite_enum_pigeonhole() {
    expect(
        &source(
            ENUM,
            "(declare-const x E)(declare-const y E)(declare-const w E)(assert (distinct x y w))",
        ),
        "unsat",
    );
}

#[test]
fn finite_record_pigeonhole() {
    let declarations = format!("{ENUM}(declare-datatype R ((r (f E))))");
    expect(
        &source(
            &declarations,
            "(declare-const x R)(declare-const y R)(declare-const w R)(assert (distinct x y w))",
        ),
        "unsat",
    );
}

#[test]
fn finite_remainder_pigeonhole() {
    expect(&source("(declare-datatype D ((a) (b) (c (tail D))))", "(declare-const x D)(declare-const y D)(declare-const w D)(assert (distinct x y w))(assert (not ((_ is c) x)))(assert (not ((_ is c) y)))(assert (not ((_ is c) w)))"), "unsat");
}

#[test]
fn finite_bool_record_pigeonhole() {
    expect(
        &source(
            "(declare-datatype R ((r (f Bool))))",
            "(declare-const x R)(declare-const y R)(declare-const w R)(assert (distinct x y w))",
        ),
        "unsat",
    );
}

#[test]
fn constructor_self_cycle() {
    expect(
        &source(NAT, "(declare-const x N)(assert (= x (s x)))"),
        "unsat",
    );
}

#[test]
fn constructor_mutual_cycle() {
    expect(
        &source(
            "(declare-datatypes ((A 0)(B 0)) (((az)(ac (ab B))) ((bz)(bc (ba A)))))",
            "(declare-const x A)(declare-const y B)(assert (= x (ac y)))(assert (= y (bc x)))",
        ),
        "unsat",
    );
}

#[test]
fn selector_only_cycle_is_allowed() {
    expect(
        &source(
            NAT,
            "(declare-const x N)(assert (= x z))(assert (= x (p x)))",
        ),
        "sat",
    );
}

#[test]
fn opaque_infinite_distinct() {
    expect(
        &source(
            NAT,
            "(declare-const x N)(declare-const y N)(declare-const w N)(assert (distinct x y w))",
        ),
        "sat",
    );
}

#[test]
fn ordinary_field_infinite_distinct() {
    expect(
        &source(
            "(declare-sort U 0)(declare-datatype R ((r (field U))))",
            "(declare-const x R)(declare-const y R)(declare-const w R)(assert (distinct x y w))",
        ),
        "sat",
    );
}

#[test]
fn datatype_uf_congruence() {
    let declarations = format!("{NAT}(declare-fun f (N) N)");
    expect(
        &source(
            &declarations,
            "(declare-const x N)(declare-const y N)(assert (= x y))(assert (distinct (f x) (f y)))",
        ),
        "unsat",
    );
}

#[test]
fn ite_let_sharing() {
    expect(
        &source(
            NAT,
            "(declare-const flag Bool)(assert flag)(assert (let ((v (ite flag (s z) z))) (= v z)))",
        ),
        "unsat",
    );
}

#[test]
fn constructor_branch_recovery() {
    expect(&source(NAT, "(declare-const x N)(assert (or (and (= x z) (= x (s z))) (= x (s (s z)))))(assert (distinct x z))"), "sat");
}

#[test]
fn tester_branch_recovery() {
    expect(
        &source(
            NAT,
            "(declare-const x N)(assert (or (and ((_ is z) x) ((_ is s) x)) (= x (s z))))",
        ),
        "sat",
    );
}

#[test]
fn wrong_selector_branch_recovery() {
    expect(&source(NAT, "(declare-const x N)(assert (or (and (= x z) (= (p x) z)) (and (= x z) (= (p x) (s z)))))(assert (distinct (p x) z))"), "sat");
}

#[test]
fn finite_record_sat() {
    let declarations = format!("{ENUM}(declare-datatype R ((r (f E))))");
    expect(&source(&declarations, "(declare-const x R)(declare-const y R)(assert (distinct x y))(assert (= (f x) a))(assert (= (f y) b))"), "sat");
}

#[test]
fn mixed_field_sorts_project() {
    let declarations = format!("{NAT}(declare-datatype R ((r (n N) (b Bool))))");
    expect(
        &source(
            &declarations,
            "(assert (= (n (r z true)) z))(assert (not (b (r z true))))",
        ),
        "unsat",
    );
}

#[test]
fn deep_shared_constructor_chain() {
    let mut value = String::from("z");
    for _ in 0..512 {
        value = format!("(s {value})");
    }
    let assertions = format!("(define-fun v () N {value})(declare-const x N)(assert (= x v))(assert (distinct (s x) (s v)))");
    expect(&source(NAT, &assertions), "unsat");
}

#[test]
fn repeated_runs_preserve_answers() {
    let problem = source(NAT, "(assert (= (p z) (s z)))");
    let first = expect(&problem, "sat");
    for _ in 0..8 {
        let next = expect(&problem, "sat");
        assert_eq!(next.model_evaluated, first.model_evaluated);
    }
}

#[test]
fn cancelled_preparation_returns_no_answer_then_recovers() {
    let problem = source(NAT, "(assert (= (p z) (s z)))");
    let token = CancellationToken::new();
    token.cancel();
    let control = CheckControl::new(&CheckLimits {
        timeout: None,
        cancellation: Some(token),
    });
    if let Ok(run) = solve_str_with_control(&problem, Rc::new(control), 1_000_000) {
        assert_eq!(run.status, "unknown");
        assert!(run.reason.is_some());
    }
    expect(&problem, "sat");
}

#[test]
fn exhausted_preparation_returns_no_answer_then_recovers() {
    let problem = source(NAT, "(assert (distinct (p (s z)) z))");
    let control = CheckControl::new(&CheckLimits::default());
    if let Ok(run) = solve_str_with_control(&problem, Rc::new(control), 0) {
        assert_eq!(run.status, "unknown");
        assert!(run.reason.is_some());
    }
    expect(&problem, "unsat");
}

#[test]
fn finite_exhaustive_oracle() {
    let pairs = [("x", "y", 0, 1), ("x", "w", 0, 2), ("y", "w", 1, 2)];
    for pattern in 0..27 {
        let mut remainder = pattern;
        let mut constraints = Vec::new();
        let mut assertions =
            String::from("(declare-const x E)(declare-const y E)(declare-const w E)");
        for (left, right, first, second) in pairs {
            let relation = remainder % 3;
            remainder /= 3;
            constraints.push((first, second, relation));
            if relation != 0 {
                let operator = if relation == 1 { "=" } else { "distinct" };
                assertions.push_str(&format!("(assert ({operator} {left} {right}))"));
            }
        }
        let satisfiable = (0..8).any(|assignment| {
            constraints.iter().all(|&(first, second, relation)| {
                let equal = ((assignment >> first) & 1) == ((assignment >> second) & 1);
                match relation {
                    0 => true,
                    1 => equal,
                    2 => !equal,
                    _ => unreachable!(),
                }
            })
        });
        expect(
            &source(ENUM, &assertions),
            if satisfiable { "sat" } else { "unsat" },
        );
    }
}

#[test]
fn same_core_assumptions_restore_constructor_labels() {
    use crate::engine::ir::AtomKind;
    use crate::engine::lit::Lit;
    use crate::engine::sat::SolveResult;
    use crate::term::Operator;

    fn guard(input: &super::Input, name: &str) -> Lit {
        input
            .atoms
            .iter()
            .find_map(|atom| {
                let AtomKind::Boolean(id) = atom.kind else {
                    return None;
                };
                let Operator::Apply(declaration) = input.term(id).operator else {
                    return None;
                };
                (input.context.declaration_name(declaration).unwrap() == name).then_some(atom.lit)
            })
            .expect("declared guard atom")
    }

    let problem = source(NAT, "(declare-const x N)(declare-const left_guard Bool)(declare-const right_guard Bool)(assert (=> left_guard (= x z)))(assert (=> right_guard (= x (s z))))");
    let control = Rc::new(CheckControl::new(&CheckLimits::default()));
    let mut prepared = super::encode::prepare_solver(&problem, control.clone(), 1_000_000).unwrap();
    let choices: usize = prepared
        .input
        .bases
        .iter()
        .map(|base| base.choices.len())
        .sum();
    println!(
        "actual input terms {}, atoms {}, constructors {}, projections {}, bases {}, choices {}",
        prepared.input.terms.len(),
        prepared.input.atoms.len(),
        prepared.input.constructors.len(),
        prepared.input.projections.len(),
        prepared.input.bases.len(),
        choices
    );
    let left = guard(&prepared.input, "left_guard");
    let right = guard(&prepared.input, "right_guard");
    let x = prepared
        .input
        .terms
        .iter()
        .find_map(|term| {
            let Operator::Apply(declaration) = term.operator else {
                return None;
            };
            (prepared
                .input
                .context
                .declaration_name(declaration)
                .unwrap()
                == "x")
                .then_some(term.term)
        })
        .expect("declared datatype constant");

    for round in 0..4 {
        for (stage, (assumptions, expected, constructor)) in [
            (vec![left, right], SolveResult::Unsat, None),
            (vec![left], SolveResult::Sat, Some(0)),
            (vec![right], SolveResult::Sat, Some(1)),
            (vec![left, right], SolveResult::Unsat, None),
        ]
        .into_iter()
        .enumerate()
        {
            let scope = round * 4 + stage;
            prepared.solver.reset_retained_bindings_for_test();
            prepared
                .solver
                .theory_mut()
                .datatype_rebind_certificate_nodes(&prepared.input);
            println!(
                "scope {scope}, proof and theory bindings reset, static certificate nodes rebound"
            );
            prepared
                .solver
                .with_artifacts_and_certificate(|_, sink| sink.set_assumptions(&assumptions))
                .unwrap();
            let result = prepared
                .solver
                .solve(&assumptions, &mut || control.poll().is_err());
            assert_eq!(result, expected, "{:?}", prepared.solver.unknown_reason());
            assert_eq!(
                prepared.receipt.borrow().records_consumed,
                prepared.records.borrow().len()
            );
            assert!(prepared.receipt.borrow().checked > 0);
            if let Some(expected_constructor) = constructor {
                let snapshot = prepared
                    .solver
                    .theory()
                    .datatype()
                    .model_snapshot()
                    .expect("accepted model snapshot");
                let model = super::model::build_with_control(
                    &prepared.input,
                    snapshot,
                    &control,
                    1_000_000,
                )
                .unwrap();
                println!(
                    "actual model nodes {}, constants {}, functions {}, selectors {}",
                    model.nodes.len(),
                    model.constants.len(),
                    model.functions.len(),
                    model.selectors.len()
                );
                let super::model::ValueNode::Datatype { constructor, .. } =
                    model.nodes[model.term_values[&x]]
                else {
                    panic!("datatype model value");
                };
                assert_eq!(constructor, expected_constructor);
            }
        }
    }
    let plugin = prepared.solver.theory().datatype();
    let cost = plugin.cost();
    assert!(cost.checks > 0);
    assert!(cost.conflicts + cost.propagations > 0);
    println!("same core SAT conflicts {}, plugin levels {}, checks {}, conflicts {}, propagations {}, splits {}", prepared.solver.stats().conflicts, plugin.levels(), cost.checks, cost.conflicts, cost.propagations, cost.splits);
}

#[test]
fn ten_thousand_shared_constructor_chain() {
    const DEPTH: usize = 10_000;
    let mut value = String::with_capacity(DEPTH * 4 + 1);
    for _ in 0..DEPTH {
        value.push_str("(s ");
    }
    value.push('z');
    for _ in 0..DEPTH {
        value.push(')');
    }
    let assertions = format!("(define-fun chain () N {value})(declare-const x N)(assert (= x chain))(assert (distinct (s x) (s chain)))");
    let control = Rc::new(CheckControl::new(&CheckLimits::default()));
    let mut prepared =
        super::encode::prepare_solver(&source(NAT, &assertions), control.clone(), 1_000_000)
            .unwrap();
    println!("large actual terms {}, atoms {}, constructors {}, projections {}, bases {}, proof clauses {}", prepared.input.terms.len(), prepared.input.atoms.len(), prepared.input.constructors.len(), prepared.input.projections.len(), prepared.input.bases.len(), prepared.solver.proof_clause_count());
    let result = prepared.solver.solve(&[], &mut || control.poll().is_err());
    assert_eq!(
        result,
        crate::engine::sat::SolveResult::Unsat,
        "{:?}",
        prepared.solver.unknown_reason()
    );
    assert!(prepared.receipt.borrow().terminal);
    assert!(prepared.receipt.borrow().checked > 0);
    assert_eq!(
        prepared.receipt.borrow().records_consumed,
        prepared.records.borrow().len()
    );
    let cost = prepared.solver.theory().datatype().cost();
    println!("large checked steps {}, SAT conflicts {}, plugin checks {}, conflicts {}, propagations {}, splits {}", prepared.receipt.borrow().checked, prepared.solver.stats().conflicts, cost.checks, cost.conflicts, cost.propagations, cost.splits);
}

#[test]
fn distinct_nullary_constructor_clash() {
    expect(&source(ENUM, "(assert (= a b))"), "unsat");
}

/// A colouring of sixteen constants with sixteen constructors, each constant restricted to a
/// prefix of the constructors: choosing a constructor per base takes a few decisions, while
/// excluding constructors one at a time took thousands.
#[test]
fn bases_choose_a_constructor_in_a_few_decisions() {
    const COLORS: usize = 16;
    let constructors: String = (0..COLORS).map(|c| format!("(u{c})")).collect();
    let declarations = format!("(declare-datatype Unit ({constructors}))");
    let mut assertions = String::new();
    for v in 0..COLORS {
        let domain: String = (0..=v).map(|c| format!(" (= p{v} u{c})")).collect();
        assertions.push_str(&format!(
            "(declare-const p{v} Unit)(assert (or false{domain}))"
        ));
    }
    for v in 0..COLORS {
        for w in (v + 1)..COLORS {
            if (v + w) % 3 != 0 {
                assertions.push_str(&format!("(assert (distinct p{v} p{w}))"));
            }
        }
    }
    let problem = source(&declarations, &assertions);
    let run = expect(&problem, "sat");
    assert!(run.model_evaluated, "{:?}", run.reason);
    let control = Rc::new(CheckControl::new(&CheckLimits::default()));
    let mut prepared = super::encode::prepare_solver(&problem, control.clone(), 1_000_000).unwrap();
    let result = prepared.solver.solve(&[], &mut || control.poll().is_err());
    assert_eq!(result, crate::engine::sat::SolveResult::Sat);
    assert_eq!(prepared.input.bases.len(), COLORS);
    let decisions = prepared.solver.stats().decisions;
    assert!(decisions <= 4 * COLORS as u64, "{decisions} decisions");
}

/// A colouring of twenty-four constants: an enumeration this large has every choice's tester tied
/// to its equality by a reconstruction clause before the search, so a tester goes false with its
/// equality rather than being decided against a constant its class already excludes.
#[test]
fn large_enumeration_testers_follow_their_equalities() {
    const COLORS: usize = 24;
    let constructors: String = (0..COLORS).map(|c| format!("(u{c})")).collect();
    let declarations = format!("(declare-datatype Unit ({constructors}))");
    let mut assertions = String::new();
    for v in 0..COLORS {
        let domain: String = (0..=v).map(|c| format!(" (= p{v} u{c})")).collect();
        assertions.push_str(&format!(
            "(declare-const p{v} Unit)(assert (or false{domain}))"
        ));
    }
    for v in 0..COLORS {
        for w in (v + 1)..COLORS {
            if (v + w) % 3 != 0 {
                assertions.push_str(&format!("(assert (distinct p{v} p{w}))"));
            }
        }
    }
    let problem = source(&declarations, &assertions);
    let run = expect(&problem, "sat");
    assert!(run.model_evaluated, "{:?}", run.reason);
    let control = Rc::new(CheckControl::new(&CheckLimits::default()));
    let mut prepared = super::encode::prepare_solver(&problem, control.clone(), 1_000_000).unwrap();
    let result = prepared.solver.solve(&[], &mut || control.poll().is_err());
    assert_eq!(result, crate::engine::sat::SolveResult::Sat);
    assert_eq!(prepared.input.bases.len(), COLORS);
    let lemmas = prepared.solver.stats().theory_lemmas;
    assert!(lemmas >= (COLORS * COLORS) as u64, "{lemmas} theory lemmas");
}

/// A Bouvier-shaped colouring with a planted solution: each vertex keeps to the colours up to its
/// index, as the benchmarks' symmetry breaking does, and the edges join different planted classes.
fn planted_colouring(vertices: usize, colours: usize) -> String {
    let constructors: String = (0..colours).map(|c| format!("(u{c})")).collect();
    let declarations = format!("(declare-datatype Unit ({constructors}))");
    let mut assertions = String::new();
    for v in 0..vertices {
        assertions.push_str(&format!("(declare-const p{v} Unit)"));
        if v == 0 {
            assertions.push_str("(assert (= p0 u0))");
        } else if v < colours {
            let domain: String = (0..=v).map(|c| format!(" (= p{v} u{c})")).collect();
            assertions.push_str(&format!("(assert (or{domain}))"));
        }
    }
    let mut state = 0x2545_f491_u64;
    for v in 0..vertices {
        for w in (v + 1)..vertices {
            state = state
                .wrapping_mul(6_364_136_223_846_793_005)
                .wrapping_add(1_442_695_040_888_963_407);
            if v % colours != w % colours && (state >> 33) % 10 < 3 {
                assertions.push_str(&format!("(assert (distinct p{v} p{w}))"));
            }
        }
    }
    source(&declarations, &assertions)
}

#[test]
fn list_colouring_decides_a_planted_colouring_without_conflicts() {
    let problem = planted_colouring(24, 6);
    let (input, _) = super::input_for_test(&problem).unwrap();
    let control = CheckControl::new(&CheckLimits::default());
    let colours = super::colouring::colouring(&input, &control).unwrap();
    assert_eq!(colours.len(), 24);
    let run = expect(&problem, "sat");
    assert!(run.model_evaluated, "{:?}", run.reason);
    assert_eq!(run.conflicts, 0);
}

#[test]
fn clique_as_large_as_the_enumeration_stays_sat() {
    let run = expect(
        &source(
            "(declare-datatype Unit ((u0) (u1) (u2)))",
            "(declare-const a Unit)(declare-const b Unit)(declare-const c Unit)\
             (declare-const d Unit)(assert (distinct a b c))(assert (distinct b c d))\
             (assert (= a u0))",
        ),
        "sat",
    );
    assert!(run.model_evaluated, "{:?}", run.reason);
}

#[test]
fn clique_larger_than_the_enumeration_is_unsat_over_applications() {
    expect(
        &source(
            "(declare-datatype Place ((p0) (p1) (p2) (p3))) (declare-datatype Unit ((u0) (u1) (u2)))\
             (declare-fun u (Place) Unit)",
            "(assert (= (u p0) u0))(assert (or (= (u p1) u0) (= (u p1) u1)))\
             (assert (distinct (u p0) (u p1) (u p2) (u p3)))",
        ),
        "unsat",
    );
}

/// The cardinality schema's index among the receipt's datatype counts.
const CARDINALITY: usize = 8;

/// More terms than constructors, all kept apart: whatever the terms are, the cardinality lemma
/// over them refutes before any decision.
#[test]
fn cardinality_lemma_refutes_cliques_larger_than_their_sort() {
    let cases = [
        (
            "(declare-datatype U ((u0) (u1) (u2)))",
            "(declare-const x U)(declare-const y U)(declare-const z U)(declare-const w U)\
             (assert (distinct x y z w))",
        ),
        (
            "(declare-datatype P (par (T) ((a) (b))))",
            "(declare-const x (P Bool))(declare-const y (P Bool))(declare-const z (P Bool))\
             (assert (distinct x y z))",
        ),
        (
            "(declare-datatype Place ((p1) (p2) (p3))) (declare-datatype Unit ((c0) (c1)))\
             (declare-fun u (Place) Unit)",
            "(assert (distinct (u p1) (u p2) (u p3)))",
        ),
        (
            "(declare-datatype U ((u0) (u1))) (declare-datatype R ((mk (f U)) (nul)))",
            "(declare-const x U)(declare-const y U)(assert (distinct x y (f nul)))",
        ),
        (
            "(declare-datatype U ((u0) (u1)))",
            "(declare-const x U)(declare-const y U)(declare-const p Bool)\
             (assert (distinct x y (ite p x u1)))",
        ),
        (
            "(declare-datatype U ((u0) (u1)))",
            "(declare-const x U)(declare-const y U)\
             (define-fun g ((a U)) U (ite (= a u0) u1 u0))\
             (assert (let ((z (g x))) (distinct x z y)))",
        ),
        (
            "(declare-datatype S1 ((only)))",
            "(declare-const x S1)(declare-const y S1)(assert (not (= x y)))",
        ),
        (
            "(declare-datatype U ((u0) (u1)))",
            "(declare-const x U)(declare-const y U)(declare-const z U)(assert (distinct x y))\
             (assert (distinct y z))(assert (distinct x z))",
        ),
    ];
    for (declarations, assertions) in cases {
        let problem = source(declarations, assertions);
        let run = expect(&problem, "unsat");
        assert!(
            run.proof.datatype[CARDINALITY] > 0,
            "{:?}\n{problem}",
            run.proof.datatype
        );
        assert_eq!(run.conflicts, 0, "{problem}");
    }
}

/// Without a clique larger than the sort, no cardinality lemma is drawn and the answer stands.
#[test]
fn cardinality_lemma_leaves_cliques_within_their_sort_alone() {
    let cases = [
        (
            "(declare-datatype U ((u0) (u1) (u2)))",
            "(declare-const x U)(declare-const y U)(declare-const z U)(declare-const w U)\
             (assert (distinct x y))(assert (distinct x z))(assert (distinct y z))\
             (assert (distinct w x))(assert (distinct w y))",
            "sat",
        ),
        (
            "(declare-datatype U ((u0) (u1))) (declare-datatype O ((none) (some (val U))))",
            "(declare-const x O)(declare-const y O)(declare-const z O)(assert (distinct x y z))",
            "sat",
        ),
        (
            "(declare-datatype U ((u0) (u1)))",
            "(declare-const x U)(declare-const y U)(declare-const z U)(declare-const p Bool)\
             (assert (or (distinct x y z) p))",
            "sat",
        ),
        (
            "(declare-datatype U ((u0) (u1)))",
            "(declare-const x U)(declare-const y U)(assert (= x x))(assert (distinct x y))",
            "sat",
        ),
    ];
    for (declarations, assertions, status) in cases {
        let problem = source(declarations, assertions);
        let run = expect(&problem, status);
        assert_eq!(run.proof.datatype[CARDINALITY], 0, "{problem}");
    }
}

/// An odd cycle over two constants is unsat with no clique larger than its sort, and every term
/// keeps two neighbours: no cardinality lemma is drawn over a clique short of k + 1 terms.
#[test]
fn cardinality_lemma_is_not_drawn_without_a_full_clique() {
    let run = expect(
        &source(
            "(declare-datatype U ((u0) (u1)))",
            "(declare-const a U)(declare-const b U)(declare-const c U)(declare-const d U)\
             (declare-const e U)(assert (distinct a b))(assert (distinct b c))\
             (assert (distinct c d))(assert (distinct d e))(assert (distinct e a))",
        ),
        "unsat",
    );
    assert_eq!(run.proof.datatype[CARDINALITY], 0);
}

/// A triangle over two constants beside a four-cycle through one of its corners: the clique grows
/// only through terms adjacent to every member so far, so it never takes a cycle term after the
/// first corner pair.
#[test]
fn cardinality_lemma_grows_its_clique_through_common_neighbours() {
    let run = expect(
        &source(
            "(declare-datatype U ((u0) (u1)))",
            "(declare-const a U)(declare-const b U)(declare-const c U)(declare-const d U)\
             (declare-const e U)(declare-const f U)(assert (distinct a b))(assert (distinct a d))\
             (assert (distinct d e))(assert (distinct e f))(assert (distinct f a))\
             (assert (distinct a c))(assert (distinct b c))",
        ),
        "unsat",
    );
    assert!(
        run.proof.datatype[CARDINALITY] > 0,
        "{:?}",
        run.proof.datatype
    );
    assert_eq!(run.conflicts, 0);
}

mod parsed_binding {
    use std::rc::Rc;

    use crate::check_control::CheckControl;
    use crate::engine::datatype::{bridge, solve_script, solve_script_core};
    use crate::query::CheckLimits;

    const DECLARATIONS: &str = "(declare-datatype E ((a) (b))) (declare-datatype P ((pair (left E) (right E)))) (declare-const x E)";

    fn control() -> Rc<CheckControl> {
        Rc::new(CheckControl::new(&CheckLimits::default()))
    }

    fn altered(original: &str, replacement: &str) -> bridge::Input {
        let mut input = bridge::source(&format!("{DECLARATIONS}{replacement}")).unwrap();
        input.source = bridge::source(&format!("{DECLARATIONS}{original}"))
            .unwrap()
            .source;
        input
    }

    #[test]
    fn parsed_binding_rejects_each_changed_root_before_sat_and_unsat() {
        let cases = [
            (
                "(assert (and (= x a) (= x b)))",
                "(assert (or (= x a) (= x b)))",
                "sat",
            ),
            (
                "(assert (or (= x a) (= x b)))",
                "(assert (and (= x a) (= x b)))",
                "unsat",
            ),
            ("(assert (= a b))", "(assert (= a a))", "sat"),
            ("(assert (= a a))", "(assert (= a b))", "unsat"),
            (
                "(assert (= (left (pair a b)) b))",
                "(assert (= (right (pair a b)) b))",
                "sat",
            ),
            (
                "(assert (= (left (pair a b)) a))",
                "(assert (= (right (pair a b)) a))",
                "unsat",
            ),
            ("(assert ((_ is a) b))", "(assert ((_ is b) b))", "sat"),
            ("(assert ((_ is a) a))", "(assert ((_ is b) a))", "unsat"),
            (
                "(assert (= x a)) (assert (= x b))",
                "(assert (= x a))",
                "sat",
            ),
            (
                "(assert (= a a)) (assert (= a b))",
                "(assert (= a b))",
                "unsat",
            ),
            ("(assert (not (= a a)))", "(assert (= a a))", "sat"),
            ("(assert (not (= a b)))", "(assert (= a b))", "unsat"),
        ];
        for (original, replacement, status) in cases {
            let translated = bridge::source(&format!("{DECLARATIONS}{replacement}")).unwrap();
            let (run, _) = solve_script(translated, control(), usize::MAX).unwrap();
            assert_eq!(run.status, status, "{replacement}");
            assert!(
                solve_script(altered(original, replacement), control(), usize::MAX).is_err(),
                "{original}"
            );
            assert!(
                solve_script_core(
                    altered(original, replacement),
                    control(),
                    usize::MAX,
                    &mut || false
                )
                .is_err(),
                "{original}"
            );
            assert!(
                crate::engine::datatype::slots::solve(altered(original, replacement), control())
                    .is_err(),
                "{original}"
            );
        }
    }

    #[test]
    fn parsed_binding_rejects_changed_wide_enumeration_definitions() {
        const COLORS: usize = 24;
        let constructors: String = (0..COLORS).map(|c| format!("(u{c})")).collect();
        let domain: String = (0..COLORS).map(|c| format!(" (= value u{c})")).collect();
        let mut original = format!(
            "(declare-datatype U ({constructors}))\
             (declare-fun f (U) U)\
             (define-fun domain ((value U)) Bool (or false{domain}))"
        );
        for c in 0..COLORS {
            original.push_str(&format!(
                "(declare-const p{c} U)(assert (= p{c} u{c}))\
                 (assert (domain p{c}))(assert (= (f p{c}) p{c}))"
            ));
        }
        let changed = original.replacen("(or false", "(and false", 1);
        for (parsed, translated, status) in
            [(&original, &changed, "unsat"), (&changed, &original, "sat")]
        {
            let (run, _) =
                solve_script(bridge::source(translated).unwrap(), control(), usize::MAX).unwrap();
            assert_eq!(run.status, status);
            let altered = || {
                let mut input = bridge::source(translated).unwrap();
                input.source = bridge::source(parsed).unwrap().source;
                input
            };
            assert!(solve_script(altered(), control(), usize::MAX).is_err());
            assert!(solve_script_core(altered(), control(), usize::MAX, &mut || false).is_err());
            assert!(crate::engine::datatype::slots::solve(altered(), control()).is_err());
        }
    }

    #[test]
    fn sat_finalization_rechecks_parsed_assertions_on_a_shared_export() {
        let original = format!("{DECLARATIONS}(assert (= x a))");
        let changed = format!("{DECLARATIONS}(assert (= x b))");
        let (_, accepted) =
            solve_script(bridge::source(&original).unwrap(), control(), usize::MAX).unwrap();
        let mut accepted = accepted.unwrap();
        Rc::get_mut(&mut accepted.input).unwrap().source =
            bridge::source(&changed).unwrap().source.into();
        assert!(super::super::evaluate::finalize(
            &accepted.input,
            accepted.model,
            &[],
            &control(),
            usize::MAX
        )
        .is_err());
    }

    #[test]
    fn sat_finalization_rejects_an_input_without_parsed_source() {
        let text = format!("{DECLARATIONS}(assert (= x a))");
        let (_, accepted) =
            solve_script(bridge::source(&text).unwrap(), control(), usize::MAX).unwrap();
        let mut accepted = accepted.unwrap();
        Rc::get_mut(&mut accepted.input).unwrap().source = None;
        let reason = super::super::evaluate::finalize(
            &accepted.input,
            accepted.model,
            &[],
            &control(),
            usize::MAX,
        )
        .err()
        .unwrap();
        assert!(reason.contains("parsed source is missing"), "{reason}");
    }

    #[test]
    fn parsed_binding_rejects_changed_model_names_and_qualification() {
        let text = "(declare-sort U 0) \
            (declare-datatype P (par (T) ((empty) (pair (value T))))) \
            (declare-const x (P U)) (declare-fun f (U) U) \
            (assert (= x (as empty (P U))))";
        for change in 0..6 {
            let mut input = bridge::source(text).unwrap();
            let instance = &input.signature.sorts[0];
            let constructor = &instance.constructors[1];
            match change {
                0 => input.names.sort(instance.sort, "Other".into(), false),
                1 => input
                    .names
                    .symbol(constructor.declaration, "other".into(), false),
                2 => input
                    .names
                    .symbol(constructor.selectors[0], "other".into(), false),
                3 => input.names.symbol(
                    input
                        .context
                        .declaration_at(input.context.storage_stats().live_declarations as u32 - 1),
                    "other".into(),
                    false,
                ),
                4 => input
                    .names
                    .symbol(constructor.declaration, "pair".into(), true),
                _ => input
                    .names
                    .sort(input.context.bool_sort(), "Bool".into(), true),
            }
            assert!(
                input
                    .source
                    .check_names(
                        &input.context,
                        &input.signature,
                        &input.names,
                        &control(),
                        usize::MAX,
                    )
                    .is_err(),
                "change {change}"
            );
        }
    }

    #[test]
    fn parsed_evaluator_rejects_a_wrong_model_of_bound_assertions() {
        let text = "(declare-datatype N ((z) (s (p N)))) (declare-const x N) (assert (= x (s z)))";
        let (_, accepted) =
            solve_script(bridge::source(text).unwrap(), control(), usize::MAX).unwrap();
        let mut accepted = accepted.unwrap();
        let zero = accepted
            .model
            .nodes
            .iter()
            .position(|node| {
                matches!(
                    node,
                    crate::engine::datatype::model::ValueNode::Datatype { constructor: 0, .. }
                )
            })
            .unwrap();
        assert_eq!(accepted.model.constants.len(), 1);
        accepted.model.constants[0].1 = zero;
        let export = super::super::evaluate::export(
            &accepted.input,
            &accepted.model,
            &[],
            &control(),
            usize::MAX,
        )
        .unwrap();
        let reason = accepted
            .input
            .source
            .as_ref()
            .unwrap()
            .evaluate(&accepted.input, &export, &control(), usize::MAX)
            .unwrap_err();
        assert!(reason.contains("FalseAssertion(0)"), "{reason}");
    }

    #[test]
    fn parsed_binding_checks_declarations_and_selector_positions() {
        let mut input =
            bridge::source(&format!("{DECLARATIONS}(assert (= (left (pair a b)) a))")).unwrap();
        input.signature.sorts[1].constructors[0]
            .selectors
            .swap(0, 1);
        assert!(input
            .source
            .check(
                &input.context,
                &input.signature,
                &input.assertions,
                &control(),
                usize::MAX
            )
            .is_err());
        let input = bridge::source(&format!("{DECLARATIONS}(assert (= a a))")).unwrap();
        let mut signature = input.signature.clone();
        signature.sorts[0].constructors.swap(0, 1);
        assert!(input
            .source
            .check(
                &input.context,
                &signature,
                &input.assertions,
                &control(),
                usize::MAX
            )
            .is_err());
        let mut signature = input.signature.clone();
        signature.sorts[0].constructors[0].tester = signature.sorts[0].constructors[1].tester;
        assert!(input
            .source
            .check(
                &input.context,
                &signature,
                &input.assertions,
                &control(),
                usize::MAX
            )
            .is_err());
    }

    #[test]
    fn parsed_binding_preserves_equality_orientation_and_assertion_occurrences() {
        for (source, target) in [
            ("(assert (= x a))", "(assert (= a x))"),
            ("(assert (= x a)) (assert (= x a))", "(assert (= x a))"),
            (
                "(assert (= x a)) (assert (= x b))",
                "(assert (= x b)) (assert (= x a))",
            ),
        ] {
            let input = altered(source, target);
            assert!(input
                .source
                .check(
                    &input.context,
                    &input.signature,
                    &input.assertions,
                    &control(),
                    usize::MAX
                )
                .is_err());
        }
    }

    #[test]
    fn parsed_binding_keeps_definition_scopes_and_match_fields() {
        let text = "(declare-datatype N ((z) (s (p N))))
        (define-fun identity ((x N)) N (let ((y x)) y))
        (define-fun unstep ((x N)) N (match x ((z z) ((s y) (identity y)))))
        (declare-const x N)
        (assert (= (let ((x (s z))) (unstep x)) z))
        (assert (= (unstep (s (s z))) (s z)))
        (assert (=> true true true)) (assert (xor true false false))
        (assert (= x x x))";
        let (run, accepted) =
            solve_script(bridge::source(text).unwrap(), control(), usize::MAX).unwrap();
        assert_eq!(run.status, "sat");
        assert!(accepted.is_some());
        let replacement = text.replace("(identity y)", "(identity x)");
        let mut input = bridge::source(&replacement).unwrap();
        input.source = bridge::source(text).unwrap().source;
        assert!(solve_script(input, control(), usize::MAX).is_err());
    }

    #[test]
    fn parsed_binding_supports_parametric_mutual_types_and_unused_match_cases() {
        let text = "(declare-datatype List (par (T) ((nil) (cons (head T) (tail (List T))))))
        (declare-datatypes ((A 0) (B 0)) (((az) (ab (toB B))) ((bz) (ba (toA A)))))
        (declare-const xs (List Bool))
        (assert (= xs (cons true (as nil (List Bool)))))
        (assert (match xs ((nil false) ((cons h t) h))))
        (assert (= (toB (ab bz)) bz))";
        let (run, model) =
            solve_script(bridge::source(text).unwrap(), control(), usize::MAX).unwrap();
        assert_eq!(run.status, "sat");
        assert!(model.is_some());
    }

    #[test]
    fn parsed_binding_does_not_merge_generated_and_user_declaration_names() {
        let text = "(declare-datatype E ((a) (b))) (declare-const |a!1| E)
        (assert (= |a!1| b)) (assert (distinct a |a!1|))";
        let (run, _) = solve_script(bridge::source(text).unwrap(), control(), usize::MAX).unwrap();
        assert_eq!(run.status, "sat");
    }

    #[test]
    fn parsed_binding_obeys_stops_and_bounds_and_handles_deep_terms() {
        let text = "(declare-datatype N ((z) (s (p N)))) (assert (= z z))";
        let input = bridge::source(text).unwrap();
        assert!(input
            .source
            .check(
                &input.context,
                &input.signature,
                &input.assertions,
                &control(),
                0
            )
            .is_err());
        let limits = CheckLimits {
            timeout: Some(std::time::Duration::ZERO),
            ..CheckLimits::default()
        };
        let stopped = CheckControl::new(&limits);
        assert!(input
            .source
            .check(
                &input.context,
                &input.signature,
                &input.assertions,
                &stopped,
                usize::MAX
            )
            .is_err());
        let term = format!("{}z{}", "(s ".repeat(2048), ")".repeat(2048));
        let input = bridge::source(&format!(
            "(declare-datatype N ((z) (s (p N)))) (assert (= {term} {term}))"
        ))
        .unwrap();
        input
            .source
            .check(
                &input.context,
                &input.signature,
                &input.assertions,
                &control(),
                usize::MAX,
            )
            .unwrap();
    }
}
