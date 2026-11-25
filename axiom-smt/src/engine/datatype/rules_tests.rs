//! The datatype rules' acceptance: exact sorts through mutual recursion and parameters, checked
//! schema instances for clashes and cycles, the rules applied as facts and merges arrive, and the
//! checker refusing an UNSAT whose witness was planted wrong.

use std::cell::Cell;
use std::rc::Rc;

use super::check::{Schema, Witness};
use super::encode::prepare_solver;
use super::plugin::{Cost, WITNESS_PLANT};
use super::tests::{expect, source};
use super::{input_for_test, solve_str, Input};
use crate::check_control::CheckControl;
use crate::engine::ir::AtomKind;
use crate::engine::sat::SolveResult;
use crate::query::CheckLimits;
use crate::term::{Declaration, Operator};

const NAT: &str = "(declare-datatype N ((z) (s (p N))))";
const FOREST: &str = "(declare-datatypes ((Tree 1) (Forest 1)) ((par (T) ((leaf) (node (value T) (children (Forest T))))) (par (T) ((nil) (cons (first (Tree T)) (rest (Forest T)))))))";
const LIST: &str =
    "(declare-datatypes ((List 1)) ((par (T) ((none) (cell (head T) (tail (List T)))))))";
const MUTUAL: &str = "(declare-datatypes ((A 0)(B 0)) (((az)(ac (ab B))) ((bz)(bc (ba A)))))";

const DISJOINT: usize = 5;
const CYCLE: usize = 7;
const CARDINALITY: usize = 8;

#[derive(Clone, Copy)]
enum Role {
    Constructor,
    Tester,
    Selector(usize),
}

/// Asserts that every constructor, tester and selector application has the sorts of the one
/// instance its declaration belongs to; the number of each kind seen.
fn assert_exact_sorts(input: &Input) -> [usize; 3] {
    let sorts = &input.signature.sorts;
    let mut roles = Vec::<(Declaration, usize, usize, Role)>::new();
    for (sort_index, sort) in sorts.iter().enumerate() {
        for (constructor_index, constructor) in sort.constructors.iter().enumerate() {
            let mut declarations = vec![
                (constructor.declaration, Role::Constructor),
                (constructor.tester, Role::Tester),
            ];
            declarations.extend(
                constructor
                    .selectors
                    .iter()
                    .enumerate()
                    .map(|(field, &selector)| (selector, Role::Selector(field))),
            );
            for (declaration, role) in declarations {
                assert!(
                    roles.iter().all(|row| row.0 != declaration),
                    "one declaration names two instances"
                );
                roles.push((declaration, sort_index, constructor_index, role));
            }
        }
    }
    let boolean = input.term(input.true_id).sort;
    let mut seen = [0; 3];
    for term in &input.terms {
        let Operator::Apply(declaration) = term.operator else {
            continue;
        };
        let Some(&(_, sort_index, constructor_index, role)) =
            roles.iter().find(|row| row.0 == declaration)
        else {
            continue;
        };
        let instance = &sorts[sort_index];
        let constructor = &instance.constructors[constructor_index];
        let arguments: Vec<_> = term
            .arguments
            .iter()
            .map(|&argument| input.term(argument).sort)
            .collect();
        match role {
            Role::Constructor => {
                assert_eq!(term.sort, instance.sort);
                assert_eq!(arguments, constructor.fields);
                seen[0] += 1;
            }
            Role::Tester => {
                assert_eq!(term.sort, boolean);
                assert_eq!(arguments, [instance.sort]);
                seen[1] += 1;
            }
            Role::Selector(field) => {
                assert_eq!(term.sort, constructor.fields[field]);
                assert_eq!(arguments, [instance.sort]);
                seen[2] += 1;
            }
        }
    }
    for constructor in &input.constructors {
        assert_eq!(
            input.term(constructor.id).sort,
            sorts[constructor.sort_index].sort
        );
    }
    for tester in &input.testers {
        assert_eq!(
            input.term(tester.argument).sort,
            sorts[tester.sort_index].sort
        );
    }
    for base in &input.bases {
        assert_eq!(input.term(base.id).sort, sorts[base.sort_index].sort);
        for choice in &base.choices {
            assert_eq!(
                input.term(choice.reconstruction).sort,
                sorts[base.sort_index].sort
            );
        }
    }
    for projection in &input.projections {
        assert_eq!(
            input.term(projection.selector).sort,
            input.term(projection.argument).sort
        );
    }
    seen
}

fn named(input: &Input, name: &str) -> usize {
    let term = input
        .terms
        .iter()
        .find(|term| {
            matches!(term.operator, Operator::Apply(declaration)
                if input.context.declaration(declaration).unwrap().name == name)
        })
        .unwrap();
    input.signature.sort_index(term.sort).unwrap()
}

#[test]
fn mutually_recursive_and_parametric_terms_keep_exact_sorts() {
    let declarations = format!("{NAT}{FOREST}");
    let constants =
        "(declare-const t (Tree N))(declare-const f (Forest Bool))(declare-const g (Forest N))";
    let sat = format!(
        "{constants}(assert (= t (node (s z) (cons (as leaf (Tree N)) g))))\
         (assert (= f (cons (node true (as nil (Forest Bool))) (as nil (Forest Bool)))))\
         (assert (= (value t) (s z)))(assert ((_ is leaf) (first (children t))))\
         (assert (= (rest (children t)) g))(assert (value (first f)))"
    );
    let (input, _) = input_for_test(&source(&declarations, &sat)).unwrap();
    let seen = assert_exact_sorts(&input);
    assert!(seen.iter().all(|&count| count > 0), "{seen:?}");
    let (t, f, g) = (named(&input, "t"), named(&input, "f"), named(&input, "g"));
    assert!(t != f && t != g && f != g);
    let forest_of = |tree: usize| {
        let fields = &input.signature.sorts[tree].constructors[1].fields;
        input.signature.sort_index(fields[1]).unwrap()
    };
    assert_eq!(forest_of(t), g);
    assert_ne!(forest_of(t), f);
    let run = expect(&source(&declarations, &sat), "sat");
    assert!(run.model_evaluated, "{:?}", run.reason);
    let cyclic = format!(
        "{constants}(assert (= t (node (s z) (cons t g))))(assert (= f (as nil (Forest Bool))))"
    );
    let (input, _) = input_for_test(&source(&declarations, &cyclic)).unwrap();
    assert!(assert_exact_sorts(&input)[0] > 0);
    let run = expect(&source(&declarations, &cyclic), "unsat");
    assert!(run.proof.datatype[CYCLE] > 0, "{:?}", run.proof.datatype);
}

#[test]
fn constructor_clashes_yield_checked_disjointness_instances() {
    let nat_list = format!("{NAT}{LIST}");
    let nat_forest = format!("{NAT}{FOREST}");
    for (declarations, assertions) in [
        (NAT, "(assert (= z (s z)))"),
        (
            NAT,
            "(declare-const x N)(declare-const y N)(assert (= x (s y)))(assert (= x z))",
        ),
        (
            &nat_list,
            "(declare-const l (List N))(assert (= l (cell z (as none (List N)))))\
             (assert (= l (as none (List N))))",
        ),
        (
            &nat_forest,
            "(declare-const t (Tree Bool))(assert (= t (as leaf (Tree Bool))))\
             (assert (= t (node true (as nil (Forest Bool)))))",
        ),
        (
            MUTUAL,
            "(declare-const x A)(declare-const y B)(assert (= x (ac y)))(assert (= y bz))\
             (assert (= (ab x) (bc az)))",
        ),
    ] {
        let text = source(declarations, assertions);
        let run = expect(&text, "unsat");
        assert!(run.proof.datatype[DISJOINT] > 0, "{text}");
    }
}

#[test]
fn cyclic_ground_terms_yield_checked_cycle_instances() {
    let nat_forest = format!("{NAT}{FOREST}");
    for (declarations, assertions) in [
        (NAT, "(declare-const x N)(assert (= x (s x)))"),
        (NAT, "(declare-const x N)(assert (= x (s (s (s x)))))"),
        (MUTUAL, "(declare-const x A)(assert (= x (ac (bc x))))"),
        (
            &nat_forest,
            "(declare-const t (Tree N))(assert (= t (node z (cons t (as nil (Forest N))))))",
        ),
        (
            LIST,
            "(declare-const l (List Bool))(assert (= l (cell true (cell false l))))",
        ),
    ] {
        let text = source(declarations, assertions);
        let run = expect(&text, "unsat");
        assert!(run.proof.datatype[CYCLE] > 0, "{text}");
    }
}

/// The search result and the plugin's cost for `assertions` over naturals and a three-case
/// enumeration.
fn search(assertions: &str) -> (SolveResult, Cost) {
    let text = source(
        &format!("{NAT}(declare-datatype C ((r) (g) (b)))"),
        assertions,
    );
    let control = Rc::new(CheckControl::new(&CheckLimits::default()));
    let mut prepared = prepare_solver(&text, control.clone(), usize::MAX).unwrap();
    let result = prepared.solver.solve(&[], &mut || control.poll().is_err());
    (result, prepared.solver.theory().datatype().cost())
}

#[test]
fn a_constructor_clash_is_found_at_the_merge() {
    let (result, cost) =
        search("(declare-const x N)(declare-const y N)(assert (= x (s y)))(assert (= x z))");
    assert!(matches!(result, SolveResult::Unsat));
    assert_eq!((cost.checks, cost.conflicts), (0, 1), "{cost:?}");
}

#[test]
fn a_true_tester_reconstructs_at_the_fact() {
    let (result, cost) = search(
        "(declare-const x N)(assert ((_ is s) x))(assert (= (p x) z))(assert (distinct x (s z)))",
    );
    assert!(matches!(result, SolveResult::Unsat));
    assert_eq!(cost.checks, 0, "{cost:?}");
    assert!(cost.propagations > 0, "{cost:?}");
}

#[test]
fn the_last_open_case_is_implied_at_the_fact() {
    let (result, cost) = search(
        "(declare-const c C)(assert (not ((_ is r) c)))(assert (not ((_ is g) c)))(assert (distinct c b))",
    );
    assert!(matches!(result, SolveResult::Unsat));
    assert_eq!(cost.checks, 0, "{cost:?}");
}

#[test]
fn every_case_false_conflicts_at_the_fact() {
    let (result, cost) = search(
        "(declare-const c C)(assert (not ((_ is r) c)))(assert (not ((_ is g) c)))(assert (not ((_ is b) c)))",
    );
    assert!(matches!(result, SolveResult::Unsat));
    assert_eq!((cost.checks, cost.conflicts), (0, 1), "{cost:?}");
}

#[test]
fn an_equality_between_different_constructors_is_false_at_the_merge() {
    let (result, cost) = search(
        "(declare-const x N)(declare-const y N)(assert (= x z))(assert (= y (s z)))\
         (assert (or (= x y) (= x (s y))))",
    );
    assert!(matches!(result, SolveResult::Unsat));
    assert_eq!((cost.checks, cost.conflicts), (0, 0), "{cost:?}");
    assert!(cost.propagations >= 2, "{cost:?}");
}

#[test]
fn a_tester_on_a_constructed_class_is_decided_at_the_merge() {
    let (result, cost) = search(
        "(declare-const x N)(declare-const c C)(assert (= x (s z)))(assert (= c g))\
         (assert (or ((_ is z) x) ((_ is b) c)))",
    );
    assert!(matches!(result, SolveResult::Unsat));
    assert_eq!((cost.checks, cost.conflicts), (0, 0), "{cost:?}");
}

#[test]
fn only_final_checks_pass_over_every_term() {
    let mut assertions = String::from("(declare-const x0 N)");
    for index in 1..64 {
        assertions.push_str(&format!(
            "(declare-const x{index} N)(assert (or (= x{index} (s x{})) (= x{index} z)))",
            index - 1
        ));
    }
    let (result, cost) = search(&assertions);
    assert!(matches!(result, SolveResult::Sat));
    assert!(cost.checks <= 8, "{cost:?}");
}

thread_local! {
    static PLANTED: Cell<usize> = const { Cell::new(0) };
}

/// Checks that `text` is a checked UNSAT using `schema`, then that the same search with `plant`
/// rewriting the witnesses is not.
fn refused_under_plant(text: &str, schema: usize, plant: fn(&Input, &mut Witness)) {
    let clean = expect(text, "unsat");
    assert!(
        clean.proof.datatype[schema] > 0,
        "{:?}",
        clean.proof.datatype
    );
    PLANTED.set(0);
    WITNESS_PLANT.set(Some(plant));
    let planted = solve_str(text);
    WITNESS_PLANT.set(None);
    assert!(PLANTED.get() > 0, "the plant found no witness to rewrite");
    assert!(
        !matches!(planted, Ok(ref run) if run.status == "unsat"),
        "a planted witness was accepted"
    );
    let restored = expect(text, "unsat");
    assert_eq!(restored.proof.datatype, clean.proof.datatype);
}

/// Recomputes a cycle's equality list from its edges, so only the edge itself is wrong.
fn cycle_equalities(
    input: &Input,
    edges: &[(usize, usize, usize)],
) -> Vec<(crate::engine::ir::IrId, crate::engine::ir::IrId)> {
    edges
        .iter()
        .map(|&(source, field, target)| {
            (
                input.constructors[source].arguments[field],
                input.constructors[target].id,
            )
        })
        .collect()
}

#[test]
fn checker_refuses_a_planted_clash_between_equal_constructors() {
    /// Names the `s` application of a real clash on both sides, so the equality premise holds
    /// and only the constructors' identity tells it is no clash.
    fn plant(input: &Input, witness: &mut Witness) {
        let Schema::Disjoint { first, second } = &mut witness.schema else {
            return;
        };
        let kind = |index: usize| input.constructors[index].constructor_index;
        let keep = if kind(*first) == 1 { *first } else { *second };
        (*first, *second) = (keep, keep);
        let id = input.constructors[keep].id;
        witness.equalities = vec![(id, id)];
        PLANTED.set(PLANTED.get() + 1);
    }
    let text = source(
        NAT,
        "(declare-const x N)(declare-const y N)(assert (= x (s y)))(assert (= x (s z)))(assert (= x z))",
    );
    refused_under_plant(&text, DISJOINT, plant);
}

#[test]
fn checker_refuses_a_planted_wrong_parameter_instance() {
    fn plant(input: &Input, witness: &mut Witness) {
        let Schema::Disjoint { first, second } = &mut witness.schema else {
            return;
        };
        let original = &input.constructors[*first];
        let Some(twin) = (0..input.constructors.len()).find(|&index| {
            let other = &input.constructors[index];
            other.constructor_index == original.constructor_index
                && other.sort_index != original.sort_index
        }) else {
            return;
        };
        *first = twin;
        witness.equalities = vec![(input.constructors[twin].id, input.constructors[*second].id)];
        PLANTED.set(PLANTED.get() + 1);
    }
    let text = source(
        &format!("{NAT}{LIST}"),
        "(declare-const l (List N))(declare-const m (List Bool))\
         (assert (= m (cell true (as none (List Bool)))))\
         (assert (= l (cell z (as none (List N)))))(assert (= l (as none (List N))))",
    );
    refused_under_plant(&text, DISJOINT, plant);
}

#[test]
fn checker_refuses_a_planted_stale_cycle_edge() {
    fn plant(input: &Input, witness: &mut Witness) {
        let Schema::Cycle { edges } = &mut witness.schema else {
            return;
        };
        let target = edges[0].2;
        let original = &input.constructors[target];
        let Some(stale) = (0..input.constructors.len()).find(|&index| {
            let other = &input.constructors[index];
            other.sort_index == original.sort_index
                && other.constructor_index == original.constructor_index
                && edges.iter().all(|edge| edge.0 != index && edge.2 != index)
        }) else {
            return;
        };
        for edge in edges.iter_mut() {
            if edge.0 == target {
                edge.0 = stale;
            }
            if edge.2 == target {
                edge.2 = stale;
            }
        }
        witness.equalities = cycle_equalities(input, edges);
        PLANTED.set(PLANTED.get() + 1);
    }
    let text = source(
        NAT,
        "(declare-const x N)(declare-const y N)(assert (= x (s y)))(assert (= y (s x)))(assert (distinct y (s z)))",
    );
    refused_under_plant(&text, CYCLE, plant);
}

#[test]
fn checker_refuses_a_planted_cardinality_lemma_over_too_few_terms() {
    /// Drops the last member and its pairs, leaving k terms that k constants can keep apart.
    fn plant(input: &Input, witness: &mut Witness) {
        let Schema::Cardinality { members, .. } = &mut witness.schema else {
            return;
        };
        let dropped = members.pop().expect("a member");
        witness.clause.retain(|&literal| {
            !input.atoms.iter().any(|atom| {
                atom.lit == literal
                    && matches!(atom.kind, AtomKind::Equality(left, right) if left == dropped || right == dropped)
            })
        });
        PLANTED.set(PLANTED.get() + 1);
    }
    let text = source(
        "(declare-datatype U ((u0) (u1) (u2)))",
        "(declare-const x U)(declare-const y U)(declare-const z U)(declare-const w U)\
         (assert (distinct x y z w))",
    );
    refused_under_plant(&text, CARDINALITY, plant);
}

#[test]
fn checker_refuses_a_planted_cardinality_lemma_counted_on_a_smaller_sort() {
    /// Names the two-constant sort for a clique of four terms of the three-constant one.
    fn plant(input: &Input, witness: &mut Witness) {
        let Schema::Cardinality { sort, .. } = &mut witness.schema else {
            return;
        };
        let Some(smaller) = input
            .signature
            .sorts
            .iter()
            .position(|instance| instance.constructors.len() == 2)
        else {
            return;
        };
        *sort = smaller;
        PLANTED.set(PLANTED.get() + 1);
    }
    let text = source(
        "(declare-datatype U ((u0) (u1) (u2))) (declare-datatype V ((v0) (v1)))",
        "(declare-const x U)(declare-const y U)(declare-const z U)(declare-const w U)\
         (declare-const a V)(assert (= a v0))(assert (distinct x y z w))",
    );
    refused_under_plant(&text, CARDINALITY, plant);
}
