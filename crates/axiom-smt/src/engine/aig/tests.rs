use std::cell::Cell;
use std::collections::HashMap;
use std::rc::Rc;
use std::time::Duration;

use crate::check_control::{CheckControl, StopReason};
use crate::engine::aig::{
    Aig, AigBudget, AigBudgetKind, AigError, AigLit, LoweredAig, NodeKind, RootValue,
};
use crate::engine::lit::{LBool, Lit};
use crate::engine::sat::{SolveResult, Solver};
use crate::engine::theory::NoTheory;
use crate::query::{CancellationToken, CheckLimits};

type Cnf = Vec<Vec<Lit>>;

fn budget(vars: usize, clauses: usize, work: usize) -> AigBudget {
    AigBudget {
        max_vars: vars,
        max_clauses: clauses,
        max_work: work,
    }
}

fn lower_all(aig: &Aig, roots: &[AigLit]) -> LoweredAig {
    aig.lower(
        roots,
        &budget(1 << 30, 1 << 30, 1 << 30),
        &CheckControl::new(&CheckLimits::default()),
    )
    .expect("ample budget")
}

/// A literal's value in an assignment indexed by SAT variable.
fn holds(lit: Lit, assignment: u32) -> bool {
    ((assignment >> lit.var().0) & 1 == 1) != lit.is_negated()
}

fn satisfies(cnf: &[Vec<Lit>], assignment: u32) -> bool {
    cnf.iter()
        .all(|clause| clause.iter().any(|&lit| holds(lit, assignment)))
}

/// A small shared fixture: two inputs, one gate over them.
fn small_circuit() -> (Aig<'static>, AigLit, AigLit, AigLit) {
    let mut aig = Aig::new();
    let a = aig.new_input();
    let b = aig.new_input();
    let z = aig.and(a, b);
    (aig, a, b, z)
}

#[test]
fn gate_definitions_hold_exactly_when_and_semantics_do() {
    let (aig, a, b, z) = small_circuit();
    let lowered = lower_all(&aig, &[z]);
    let a = lowered.lit_of(a).expect("non-constant");
    let b = lowered.lit_of(b).expect("non-constant");
    let z = lowered.lit_of(z).expect("non-constant");
    let def = &lowered.clauses().to_vec()[0..3];
    for assignment in 0..8u32 {
        let expected = holds(a, assignment) && holds(b, assignment);
        assert_eq!(
            satisfies(def, assignment),
            holds(z, assignment) == expected,
            "every valuation of a, b, z must agree with z = a AND b"
        );
    }
}

#[test]
fn gate_definitions_cover_every_fanin_polarity() {
    for (pa, pb) in [(false, false), (true, false), (false, true), (true, true)] {
        let mut aig = Aig::new();
        let a = aig.new_input();
        let b = aig.new_input();
        let fa = if pa { a.negate() } else { a };
        let fb = if pb { b.negate() } else { b };
        let z = aig.and(fa, fb);
        let lowered = lower_all(&aig, &[z]);
        let fa = lowered.lit_of(fa).expect("non-constant");
        let fb = lowered.lit_of(fb).expect("non-constant");
        let z = lowered.lit_of(z).expect("non-constant");
        let def = &lowered.clauses().to_vec()[0..3];
        for assignment in 0..8u32 {
            let expected = holds(fa, assignment) && holds(fb, assignment);
            assert_eq!(
                satisfies(def, assignment),
                holds(z, assignment) == expected,
                "fanin polarity ({pa}, {pb}) must define the complemented product"
            );
        }
    }
}

#[test]
fn elementary_reductions_apply_without_new_nodes() {
    let mut aig = Aig::new();
    let x = aig.new_input();
    let count = aig.node_count();
    assert_eq!(aig.and(x, AigLit::FALSE), AigLit::FALSE);
    assert_eq!(aig.and(AigLit::FALSE, x), AigLit::FALSE);
    assert_eq!(aig.and(AigLit::FALSE, AigLit::FALSE), AigLit::FALSE);
    assert_eq!(aig.and(AigLit::FALSE, AigLit::TRUE), AigLit::FALSE);
    assert_eq!(aig.and(x, AigLit::TRUE), x);
    assert_eq!(aig.and(AigLit::TRUE, x), x);
    assert_eq!(aig.and(x.negate(), AigLit::TRUE), x.negate());
    assert_eq!(aig.and(x, x), x);
    assert_eq!(aig.and(x.negate(), x.negate()), x.negate());
    assert_eq!(aig.and(x, x.negate()), AigLit::FALSE);
    assert_eq!(aig.and(x.negate(), x), AigLit::FALSE);
    assert_eq!(aig.and(AigLit::TRUE, AigLit::TRUE), AigLit::TRUE);
    assert_eq!(aig.node_count(), count, "reductions allocate no nodes");
}

#[test]
fn two_level_reductions_preserve_every_signed_assignment_without_new_nodes() {
    fn value(aig: &Aig<'_>, edge: AigLit, assignment: u32) -> bool {
        let mut values = vec![false; aig.node_count() as usize];
        for node in 1..aig.node_count() {
            values[node as usize] = match aig.node_kind(node) {
                NodeKind::False => false,
                NodeKind::Input => assignment & (1 << (node - 1)) != 0,
                NodeKind::And(left, right) => {
                    (values[left.node() as usize] != left.negated())
                        && (values[right.node() as usize] != right.negated())
                }
            };
        }
        values[edge.node() as usize] != edge.negated()
    }

    for left_negative in [false, true] {
        for right_negative in [false, true] {
            for swapped in [false, true] {
                let mut aig = Aig::new();
                let input_left = aig.new_input();
                let input_right = aig.new_input();
                let left = if left_negative {
                    input_left.negate()
                } else {
                    input_left
                };
                let right = if right_negative {
                    input_right.negate()
                } else {
                    input_right
                };
                let gate = aig.and(left, right);
                let count = aig.node_count();
                for (a, b, expected) in [
                    (gate, left, gate),
                    (gate, right, gate),
                    (gate, left.negate(), AigLit::FALSE),
                    (gate, right.negate(), AigLit::FALSE),
                    (gate.negate(), left.negate(), left.negate()),
                    (gate.negate(), right.negate(), right.negate()),
                ] {
                    let result = if swapped {
                        aig.and(b, a)
                    } else {
                        aig.and(a, b)
                    };
                    assert_eq!(result, expected);
                    assert_eq!(aig.node_count(), count);
                    for assignment in 0..4 {
                        assert_eq!(
                            value(&aig, result, assignment),
                            value(&aig, a, assignment) && value(&aig, b, assignment)
                        );
                    }
                }
            }
        }
    }
}

#[test]
fn two_level_rules_do_not_fold_the_nonabsorbing_signed_cases() {
    let mut aig = Aig::new();
    let x = aig.new_input();
    let y = aig.new_input();
    let unrelated = aig.new_input();
    let gate = aig.and(x, y);
    let count = aig.node_count();
    for (offset, (a, b)) in [
        (gate.negate(), x),
        (gate, unrelated),
        (gate.negate(), unrelated),
    ]
    .into_iter()
    .enumerate()
    {
        let result = aig.and(a, b);
        assert!(!result.is_constant());
        assert_ne!(result, a);
        assert_ne!(result, b);
        assert_eq!(aig.node_count() as usize, count as usize + offset + 1);
    }
}

#[test]
fn same_and_swapped_gates_share_one_node() {
    let mut aig = Aig::new();
    let a = aig.new_input();
    let b = aig.new_input();
    let z1 = aig.and(a, b);
    let count = aig.node_count();
    let z2 = aig.and(b, a);
    assert_eq!(z1, z2);
    assert_eq!(
        aig.node_count(),
        count,
        "the swapped gate must intern, not grow"
    );
    assert_ne!(aig.and(a.negate(), b.negate()), z1);
}

#[test]
fn signed_fanins_stay_distinct() {
    let mut aig = Aig::new();
    let a = aig.new_input();
    let b = aig.new_input();
    let gates = [
        aig.and(a, b),
        aig.and(a, b.negate()),
        aig.and(a.negate(), b),
        aig.and(a.negate(), b.negate()),
    ];
    for i in 0..gates.len() {
        for j in (i + 1)..gates.len() {
            assert_ne!(
                gates[i].node(),
                gates[j].node(),
                "a changed fanin polarity must not alias"
            );
        }
        assert!(!gates[i].is_constant());
    }
}

#[test]
fn distinct_inputs_stay_distinct() {
    let mut aig = Aig::new();
    let x = aig.new_input();
    let y = aig.new_input();
    let w = aig.new_input();
    for lit in [x, y, w] {
        assert!(!lit.is_constant());
    }
    assert_ne!(x, y);
    assert_ne!(y, w);
    assert_ne!(x, w);
    assert_ne!(x, y.negate());
    assert_ne!(x.negate(), y);
}

#[test]
fn every_root_polarity_and_both_constants_record_separately() {
    let (aig, a, _b, z) = small_circuit();
    let lowered = lower_all(&aig, &[z, z.negate(), AigLit::TRUE, AigLit::FALSE, a]);
    // Three gate clauses, then units for z, not-z, a; the true root adds none and
    // the false root is the empty clause.
    assert_eq!(lowered.clauses().len(), 7);
    let lz = lowered.lit_of(z).expect("non-constant root");
    let la = lowered.lit_of(a).expect("non-constant root");
    assert_eq!(lowered.clauses()[3], vec![lz]);
    assert_eq!(lowered.clauses()[4], vec![!lz]);
    assert!(lowered.clauses()[5].is_empty());
    assert_eq!(lowered.clauses()[6], vec![la]);
    assert_eq!(
        lowered.roots(),
        &[
            RootValue::Lit(lz),
            RootValue::Lit(!lz),
            RootValue::True,
            RootValue::False,
            RootValue::Lit(la),
        ]
    );
    assert!(lowered.lit_of(AigLit::TRUE).is_none());
    assert!(lowered.lit_of(AigLit::FALSE).is_none());
}

#[test]
fn retained_root_prefix_removes_only_support_units_and_keeps_gate_mapping() {
    let (aig, a, b, z) = small_circuit();
    let mut lowered = lower_all(
        &aig,
        &[z, AigLit::TRUE, a.negate(), AigLit::FALSE, AigLit::TRUE, b],
    );
    let original_clauses = lowered.clauses().to_vec();
    let original_roots = lowered.roots().to_vec();
    let mapping = [a, b, z].map(|edge| lowered.lit_of(edge));
    assert_eq!(lowered.retain_root_prefix(7), None);
    assert_eq!(lowered.clauses(), original_clauses);
    assert_eq!(lowered.roots(), original_roots);

    assert_eq!(lowered.retain_root_prefix(2), Some(()));
    assert_eq!(lowered.clauses(), &original_clauses[..4]);
    assert_eq!(lowered.roots(), &original_roots[..2]);
    assert_eq!([a, b, z].map(|edge| lowered.lit_of(edge)), mapping);
    assert!((0..8).any(|assignment| satisfies(&lowered.clauses().to_vec(), assignment)));
    assert!(!(0..8).any(|assignment| satisfies(&original_clauses, assignment)));
    assert_eq!(lowered.retain_root_prefix(0), Some(()));
    assert_eq!(lowered.clauses(), &original_clauses[..3]);
    assert!(lowered.roots().is_empty());
    assert_eq!([a, b, z].map(|edge| lowered.lit_of(edge)), mapping);
}

#[test]
fn repeated_root_requests_keep_separate_records() {
    let (aig, a, _b, _z) = small_circuit();
    let lowered = lower_all(
        &aig,
        &[a, a, a.negate(), a.negate(), AigLit::FALSE, AigLit::FALSE],
    );
    let la = lowered.lit_of(a).expect("non-constant root");
    // One clause per request, including the two empty clauses; the gate is not in the cone.
    assert_eq!(lowered.clauses().len(), 6);
    assert_eq!(
        lowered.roots(),
        &[
            RootValue::Lit(la),
            RootValue::Lit(la),
            RootValue::Lit(!la),
            RootValue::Lit(!la),
            RootValue::False,
            RootValue::False,
        ]
    );
    assert!(lowered.clauses()[4].is_empty());
    assert!(lowered.clauses()[5].is_empty());
}

#[test]
fn repeated_construction_and_lowering_are_identical() {
    let build = || {
        let mut aig = Aig::new();
        let a = aig.new_input();
        let b = aig.new_input();
        let c = aig.new_input();
        let g1 = aig.and(a, b);
        let g2 = aig.and(g1, c.negate());
        let g3 = aig.and(b, g2.negate());
        (aig, g1, g2, g3)
    };
    let (aig, g1, g2, g3) = build();
    let roots = [g1, g2, g3, g1.negate()];
    let first = lower_all(&aig, &roots);
    let second = lower_all(&aig, &roots);
    assert_eq!(first.num_vars(), second.num_vars());
    assert_eq!(first.clauses(), second.clauses());
    assert_eq!(first.roots(), second.roots());
    let (rebuilt, g1, g2, g3) = build();
    let roots = [g1, g2, g3, g1.negate()];
    let third = lower_all(&rebuilt, &roots);
    assert_eq!(first.num_vars(), third.num_vars());
    assert_eq!(first.clauses(), third.clauses());
    assert_eq!(first.roots(), third.roots());
}

#[test]
fn vars_budget_refuses_then_adequate_budget_succeeds() {
    let (aig, _a, _b, z) = small_circuit();
    let control = CheckControl::new(&CheckLimits::default());
    // Two inputs and the gate need three variables.
    let err = aig
        .lower(&[z], &budget(2, 1 << 30, 1 << 30), &control)
        .unwrap_err();
    assert_eq!(
        err,
        AigError::Exhausted {
            kind: AigBudgetKind::Vars,
            needed: 3,
            allowed: 2
        }
    );
    assert!(aig
        .lower(&[z], &budget(3, 1 << 30, 1 << 30), &control)
        .is_ok());
}

#[test]
fn clauses_budget_refuses_then_adequate_budget_succeeds() {
    let (aig, _a, _b, z) = small_circuit();
    let control = CheckControl::new(&CheckLimits::default());
    // Three gate clauses plus the root unit make four.
    let err = aig
        .lower(&[z], &budget(1 << 30, 3, 1 << 30), &control)
        .unwrap_err();
    assert_eq!(
        err,
        AigError::Exhausted {
            kind: AigBudgetKind::Clauses,
            needed: 4,
            allowed: 3
        }
    );
    assert!(aig
        .lower(&[z], &budget(1 << 30, 4, 1 << 30), &control)
        .is_ok());
}

#[test]
fn work_budget_refuses_then_adequate_budget_succeeds() {
    let (aig, _a, _b, z) = small_circuit();
    let control = CheckControl::new(&CheckLimits::default());
    // Three visited nodes plus four emitted clauses make seven work steps.
    let err = aig
        .lower(&[z], &budget(1 << 30, 1 << 30, 6), &control)
        .unwrap_err();
    assert_eq!(
        err,
        AigError::Exhausted {
            kind: AigBudgetKind::Work,
            needed: 7,
            allowed: 6
        }
    );
    assert!(aig
        .lower(&[z], &budget(1 << 30, 1 << 30, 7), &control)
        .is_ok());
}

#[test]
fn cancellation_is_preserved_by_the_check_control() {
    let (aig, _a, _b, z) = small_circuit();
    let token = CancellationToken::new();
    let limits = CheckLimits {
        timeout: None,
        cancellation: Some(token.clone()),
    };
    token.cancel();
    let err = aig
        .lower(
            &[z],
            &budget(1 << 30, 1 << 30, 1 << 30),
            &CheckControl::new(&limits),
        )
        .unwrap_err();
    assert_eq!(err, AigError::Stopped(StopReason::Cancelled));
    // The same request succeeds under an uncancelled control.
    let fresh = CheckLimits {
        timeout: None,
        cancellation: Some(CancellationToken::new()),
    };
    assert!(aig
        .lower(
            &[z],
            &budget(1 << 30, 1 << 30, 1 << 30),
            &CheckControl::new(&fresh)
        )
        .is_ok());
}

/// True when the altered clauses stop defining z = a AND b: some valuation of
/// the three literals separates the CNF from the gate's semantics.
fn caught(cnf: &[Vec<Lit>], a: AigLit, b: AigLit, z: AigLit, lowered: &LoweredAig) -> bool {
    let a = lowered.lit_of(a).expect("non-constant");
    let b = lowered.lit_of(b).expect("non-constant");
    let z = lowered.lit_of(z).expect("non-constant");
    (0..8u32).any(|assignment| {
        satisfies(cnf, assignment)
            != (holds(z, assignment) == (holds(a, assignment) && holds(b, assignment)))
    })
}

#[test]
fn each_gate_clause_deletion_or_polarity_flip_breaks_the_definition() {
    let (aig, a, b, z) = small_circuit();
    let lowered = lower_all(&aig, &[z]);
    let def: Cnf = lowered.clauses().to_vec()[0..3].to_vec();
    // The untouched definition is equivalent to z = a AND b on every valuation.
    assert!(
        !caught(&def, a, b, z, &lowered),
        "the exact definition must not be caught"
    );
    for clause_index in 0..3 {
        let mut deleted = def.clone();
        deleted.remove(clause_index);
        assert!(
            caught(&deleted, a, b, z, &lowered),
            "deleting clause {clause_index} must be caught by a valuation"
        );
        for literal_index in 0..def[clause_index].len() {
            let mut flipped = def.clone();
            flipped[clause_index][literal_index] = !flipped[clause_index][literal_index];
            assert!(
                caught(&flipped, a, b, z, &lowered),
                "flipping clause {clause_index} literal {literal_index} must be caught"
            );
        }
    }
}

/// The node's value under a node-indexed assignment; gates fold over their
/// signed fanins.
fn node_value(node: u32, aig: &Aig, values: &HashMap<u32, bool>) -> bool {
    match aig.node_kind(node) {
        NodeKind::False => false,
        NodeKind::Input => *values.get(&node).expect("reachable input"),
        NodeKind::And(a, b) => lit_value(a, aig, values) && lit_value(b, aig, values),
    }
}

fn lit_value(lit: AigLit, aig: &Aig, values: &HashMap<u32, bool>) -> bool {
    node_value(lit.node(), aig, values) ^ lit.negated()
}

/// Direct enumeration of every input assignment: how many make the root true.
fn enumerate_satisfying(aig: &Aig, inputs: &[AigLit], root: AigLit) -> (usize, usize) {
    let mut satisfying = 0;
    for assignment in 0..1u32 << inputs.len() {
        let values: HashMap<u32, bool> = inputs
            .iter()
            .enumerate()
            .map(|(i, lit)| (lit.node(), (assignment >> i) & 1 == 1))
            .collect();
        if lit_value(root, aig, &values) {
            satisfying += 1;
        }
    }
    (satisfying, 1 << inputs.len())
}

fn solve_lowered(lowered: &LoweredAig) -> (SolveResult, Solver<NoTheory>) {
    let mut solver = Solver::new(NoTheory);
    for _ in 0..lowered.num_vars() {
        solver.new_var();
    }
    for clause in lowered.clauses() {
        solver.add_clause(clause);
    }
    let result = solver.solve(&[], &mut || false);
    (result, solver)
}

#[test]
fn the_owned_sat_engine_solves_satisfiable_circuits_as_enumerated() {
    let mut aig = Aig::new();
    let x: Vec<AigLit> = (0..12).map(|_| aig.new_input()).collect();
    let g1 = aig.and(x[0], x[1]);
    let g2 = aig.and(x[2], x[3].negate());
    let g3 = aig.and(g1, g2);
    let g4 = aig.and(x[4], x[5].negate());
    let g5 = aig.and(g1, x[6]);
    let g6 = aig.and(g3, g4);
    let g7 = aig.and(x[7], g5.negate());
    let g8 = aig.and(g6, g7);
    let g9 = aig.and(x[8], g8);
    let g10 = aig.and(g9, x[9]);
    let root = aig.and(g10, x[10]);
    let root = aig.and(root, x[11].negate());
    let lowered = lower_all(&aig, &[root]);
    let (result, solver) = solve_lowered(&lowered);
    let (satisfying, total) = enumerate_satisfying(&aig, &x, root);
    assert!(satisfying > 0, "the fixture must be satisfiable");
    assert_eq!(
        result,
        SolveResult::Sat,
        "of {total} assignments {satisfying} make the root true"
    );
    let root_lit = lowered.lit_of(root).expect("non-constant root");
    assert_eq!(solver.model_value(root_lit), LBool::True);
    // The model's input bits are an enumerated assignment that makes the root true.
    let values: HashMap<u32, bool> = x
        .iter()
        .map(|lit| {
            let model = lowered.lit_of(*lit).expect("non-constant input");
            (lit.node(), solver.model_value(model) == LBool::True)
        })
        .collect();
    assert!(
        lit_value(root, &aig, &values),
        "the model must satisfy the root under direct evaluation"
    );
    assert_eq!(lowered.num_vars(), 24, "twelve inputs and twelve gates");
}

#[test]
fn the_owned_sat_engine_solves_unsatisfiable_circuits_as_enumerated() {
    let mut aig = Aig::new();
    let x: Vec<AigLit> = (0..4).map(|_| aig.new_input()).collect();
    let t1 = aig.and(x[0], x[1]);
    let t2 = aig.and(t1, x[2]);
    let t3 = aig.and(t2, x[3]);
    // x0 AND x1 AND x2 AND x3 AND NOT (x0 AND x1): structurally always false.
    let root = aig.and(t3, t1.negate());
    let lowered = lower_all(&aig, &[root]);
    let (result, _solver) = solve_lowered(&lowered);
    let (satisfying, total) = enumerate_satisfying(&aig, &x, root);
    assert_eq!(
        satisfying, 0,
        "no assignment of the {total} inputs makes the root true"
    );
    assert_eq!(result, SolveResult::Unsat);
}

#[test]
fn the_owned_sat_engine_solves_negated_root_circuits_as_enumerated() {
    let mut aig = Aig::new();
    let x: Vec<AigLit> = (0..4).map(|_| aig.new_input()).collect();
    let t1 = aig.and(x[0], x[1]);
    let t2 = aig.and(t1, x[2]);
    let t3 = aig.and(t2, x[3]);
    let dead = aig.and(t3, t1.negate());
    // The always-false gate's negation holds on every assignment.
    let root = dead.negate();
    let lowered = lower_all(&aig, &[root]);
    let (result, solver) = solve_lowered(&lowered);
    let (satisfying, total) = enumerate_satisfying(&aig, &x, root);
    assert_eq!(
        satisfying, total,
        "every one of the {total} assignments makes the root true"
    );
    assert_eq!(result, SolveResult::Sat);
    let dead_lit = lowered.lit_of(dead).expect("non-constant gate");
    assert_eq!(solver.model_value(dead_lit), LBool::False);
    assert_eq!(solver.model_value(!dead_lit), LBool::True);
}

#[test]
fn lit_of_is_none_outside_the_cone_and_beyond_the_graph() {
    let mut aig = Aig::new();
    let a = aig.new_input();
    let b = aig.new_input();
    let g = aig.and(a, b);
    let c = aig.new_input();
    let dead = aig.and(g, c);
    let lowered = lower_all(&aig, &[g]);
    assert!(lowered.lit_of(c).is_none(), "input outside the cone");
    assert!(
        lowered.lit_of(c.negate()).is_none(),
        "negated input outside the cone"
    );
    assert!(lowered.lit_of(dead).is_none(), "gate outside the cone");
    assert!(
        lowered
            .lit_of(AigLit::of(aig.node_count(), false))
            .is_none(),
        "node index beyond the graph"
    );
    assert_eq!(
        lowered.lit_of(a),
        Some(Var(0).pos()),
        "the cone's first input keeps its variable"
    );
    assert_eq!(
        lowered.lit_of(b),
        Some(Var(1).pos()),
        "the cone's second input keeps its variable"
    );
    assert_eq!(
        lowered.lit_of(g),
        Some(Var(2).pos()),
        "the cone's gate keeps its variable"
    );
}

// The second-layer check is fed from the real producer: the graph and its
// lowering are bridged into the neutral payload, and the check runs on the
// payload alone.

use crate::certify::bitblast::{check_bit_blast, BitBlast, BitRoot, BitWire, WireLit};
use crate::certify::SatLiteral;
use crate::engine::Var;

/// One producer graph with its requested roots.
struct CorpusGraph {
    aig: Aig<'static>,
    roots: Vec<AigLit>,
}

use crate::engine::bv_compose::bridge;

fn check_corpus_graph(graph: &CorpusGraph) -> BitBlast<u32> {
    let lowered = lower_all(&graph.aig, &graph.roots);
    let payload = bridge(&graph.aig, &lowered);
    check_bit_blast(&payload).expect("the honest payload must be accepted");
    payload
}

/// The circuits of the producer's own tests, with their requested roots.
fn producer_circuits() -> Vec<CorpusGraph> {
    let mut circuits = Vec::new();

    let (aig, _a, _b, z) = small_circuit();
    circuits.push(CorpusGraph {
        aig,
        roots: vec![z],
    });

    for (pa, pb) in [(false, false), (true, false), (false, true), (true, true)] {
        let mut aig = Aig::new();
        let a = aig.new_input();
        let b = aig.new_input();
        let z = aig.and(
            if pa { a.negate() } else { a },
            if pb { b.negate() } else { b },
        );
        circuits.push(CorpusGraph {
            aig,
            roots: vec![z],
        });
    }

    {
        let mut aig = Aig::new();
        let a = aig.new_input();
        let b = aig.new_input();
        let c = aig.new_input();
        let g1 = aig.and(a, b);
        let g2 = aig.and(g1, c.negate());
        let g3 = aig.and(b, g2.negate());
        circuits.push(CorpusGraph {
            aig,
            roots: vec![g1, g2, g3, g1.negate()],
        });
    }

    {
        let mut aig = Aig::new();
        let x: Vec<AigLit> = (0..12).map(|_| aig.new_input()).collect();
        let g1 = aig.and(x[0], x[1]);
        let g2 = aig.and(x[2], x[3].negate());
        let g3 = aig.and(g1, g2);
        let g4 = aig.and(x[4], x[5].negate());
        let g5 = aig.and(g1, x[6]);
        let g6 = aig.and(g3, g4);
        let g7 = aig.and(x[7], g5.negate());
        let g8 = aig.and(g6, g7);
        let g9 = aig.and(x[8], g8);
        let g10 = aig.and(g9, x[9]);
        let root = aig.and(g10, x[10]);
        let root = aig.and(root, x[11].negate());
        circuits.push(CorpusGraph {
            aig,
            roots: vec![root],
        });
    }

    {
        let mut aig = Aig::new();
        let x: Vec<AigLit> = (0..4).map(|_| aig.new_input()).collect();
        let t1 = aig.and(x[0], x[1]);
        let t2 = aig.and(t1, x[2]);
        let t3 = aig.and(t2, x[3]);
        let root = aig.and(t3, t1.negate());
        circuits.push(CorpusGraph {
            aig,
            roots: vec![root],
        });
    }

    {
        let mut aig = Aig::new();
        let x: Vec<AigLit> = (0..4).map(|_| aig.new_input()).collect();
        let t1 = aig.and(x[0], x[1]);
        let t2 = aig.and(t1, x[2]);
        let t3 = aig.and(t2, x[3]);
        let dead = aig.and(t3, t1.negate());
        circuits.push(CorpusGraph {
            aig,
            roots: vec![dead.negate()],
        });
    }

    {
        // Roots of the constants only: an empty cone with one empty clause.
        let mut aig = Aig::new();
        aig.new_input();
        circuits.push(CorpusGraph {
            aig,
            roots: vec![AigLit::TRUE, AigLit::FALSE],
        });
    }

    circuits
}

#[test]
fn every_producer_test_circuit_is_accepted_by_the_check() {
    let circuits = producer_circuits();
    for circuit in &circuits {
        check_corpus_graph(circuit);
    }
}

/// A splitmix64 step; the corpus is seeded so every run sees the same graphs.
struct SplitMix64(u64);

impl SplitMix64 {
    const fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    fn below(&mut self, bound: u64) -> u64 {
        self.next() % bound
    }
}

const CORPUS_SIZE: usize = 500;
// One fixed seed keeps the corpus reproducible across runs and machines.
const CORPUS_SEED: u64 = 0x51ed_5eed_c0de_5eed;
fn draw_wire(rng: &mut SplitMix64, pool: &[AigLit]) -> AigLit {
    let lit = pool[rng.below(pool.len() as u64) as usize];
    if rng.below(2) == 1 {
        lit.negate()
    } else {
        lit
    }
}

fn distinct_operand_draw(rng: &mut SplitMix64, pool: &[AigLit]) -> (AigLit, AigLit) {
    let left = rng.below(pool.len() as u64) as usize;
    let right = (left + 1 + rng.below((pool.len() - 1) as u64) as usize) % pool.len();
    (
        draw_wire(rng, &pool[left..left + 1]),
        draw_wire(rng, &pool[right..right + 1]),
    )
}

/// The seeded corpus: up to 12 inputs and 40 gate draws per graph, random
/// polarities, shared cones, roots of both polarities, repeated and constant
/// roots.
fn generate_corpus() -> Vec<CorpusGraph> {
    let mut rng = SplitMix64(CORPUS_SEED);
    (0..CORPUS_SIZE)
        .map(|_| {
            let inputs = 2 + rng.below(11) as usize;
            let gate_draws = 2 + rng.below(39) as usize;
            let mut aig = Aig::new();
            let mut pool: Vec<AigLit> = (0..inputs).map(|_| aig.new_input()).collect();
            for _ in 0..gate_draws {
                let (left, right) = distinct_operand_draw(&mut rng, &pool);
                pool.push(aig.and(left, right));
            }
            let mut roots: Vec<AigLit> = (0..(1 + rng.below(8) as usize))
                .map(|_| match rng.below(4) {
                    0 => AigLit::TRUE,
                    1 => AigLit::FALSE,
                    _ => draw_wire(&mut rng, &pool),
                })
                .collect();
            let first = aig.and(pool[0], pool[1]);
            let second = aig.and(pool[0], pool[1].negate());
            roots.extend([first, second.negate()]);
            CorpusGraph { aig, roots }
        })
        .collect()
}

fn gate_count(aig: &Aig) -> usize {
    (1..aig.node_count() as usize)
        .filter(|&node| matches!(aig.node_kind(node as u32), NodeKind::And(..)))
        .count()
}

#[test]
fn every_corpus_graph_is_accepted_by_the_check() {
    let corpus = generate_corpus();
    for (index, graph) in corpus.iter().enumerate() {
        check_corpus_graph(graph);
        assert!(
            gate_count(&graph.aig) >= 2,
            "corpus graph {index} needs at least two gates for the cycle alterations"
        );
    }
}

use crate::certify::bitblast::BitBlastError;

/// The rejection kinds observed across the alteration sweep.
#[derive(Default)]
struct RejectionTally {
    identity: usize,
    wire_variable_length: usize,
    declared_variable_count: usize,
    operand_out_of_wires: usize,
    root_out_of_wires: usize,
    cycle: usize,
    identical: usize,
    complementary: usize,
    beyond_declared: usize,
    shared_variable: usize,
    unused_variable: usize,
    extra_clause: usize,
    duplicate_clause: usize,
    missing_definition: usize,
    missing_root_unit: usize,
}

impl RejectionTally {
    fn count(&mut self, error: &BitBlastError) {
        match error {
            BitBlastError::IdentityCountMismatch { .. } => self.identity += 1,
            BitBlastError::WireVariableLengthMismatch { .. } => self.wire_variable_length += 1,
            BitBlastError::DeclaredVariableCountMismatch { .. } => {
                self.declared_variable_count += 1
            }
            BitBlastError::OperandOutOfWires { .. } => self.operand_out_of_wires += 1,
            BitBlastError::RootOutOfWires { .. } => self.root_out_of_wires += 1,
            BitBlastError::Cycle { .. } => self.cycle += 1,
            BitBlastError::IdenticalOperands { .. } => self.identical += 1,
            BitBlastError::ComplementaryOperands { .. } => self.complementary += 1,
            BitBlastError::VariableBeyondDeclared { .. } => self.beyond_declared += 1,
            BitBlastError::SharedVariable { .. } => self.shared_variable += 1,
            BitBlastError::UnusedVariable { .. } => self.unused_variable += 1,
            BitBlastError::ExtraClause { .. } => self.extra_clause += 1,
            BitBlastError::DuplicateClause { .. } => self.duplicate_clause += 1,
            BitBlastError::MissingDefinition { .. } => self.missing_definition += 1,
            BitBlastError::MissingRootUnit { .. } => self.missing_root_unit += 1,
        }
    }

    fn total(&self) -> usize {
        self.identity
            + self.wire_variable_length
            + self.declared_variable_count
            + self.operand_out_of_wires
            + self.root_out_of_wires
            + self.cycle
            + self.identical
            + self.complementary
            + self.beyond_declared
            + self.shared_variable
            + self.unused_variable
            + self.extra_clause
            + self.duplicate_clause
            + self.missing_definition
            + self.missing_root_unit
    }
}

fn expect_rejection(tally: &mut RejectionTally, payload: &BitBlast<u32>, what: String) {
    match check_bit_blast(payload) {
        Ok(_) => panic!("FINDING: an altered payload was accepted: {what}"),
        Err(error) => tally.count(&error),
    }
}

fn gates_in(payload: &BitBlast<u32>) -> Vec<usize> {
    payload
        .wires
        .iter()
        .enumerate()
        .filter(|&(_, wire)| matches!(wire, BitWire::And(..)))
        .map(|(index, _)| index)
        .collect()
}

#[test]
fn every_single_alteration_of_the_corpus_is_rejected() {
    let corpus = generate_corpus();
    assert!(corpus.len() >= 30, "the sweep needs at least 30 graphs");
    let mut tally = RejectionTally::default();
    let mut altered = 0usize;
    for (graph_index, graph) in corpus.iter().enumerate() {
        let payload = check_corpus_graph(graph);
        let name = format!("corpus graph {graph_index}");
        let wire_count = payload.wires.len() as u32;
        let vars = payload.num_vars;

        for clause in 0..payload.clauses.len() {
            let mut payload = payload.clone();
            payload.clauses.remove(clause);
            altered += 1;
            expect_rejection(
                &mut tally,
                &payload,
                format!("{name}: clause {clause} removed"),
            );
        }
        for clause in 0..payload.clauses.len() {
            let mut payload = payload.clone();
            payload.clauses.push(payload.clauses[clause].to_vec());
            altered += 1;
            expect_rejection(
                &mut tally,
                &payload,
                format!("{name}: clause {clause} duplicated"),
            );
        }
        for clause in 0..payload.clauses.len() {
            for literal in 0..payload.clauses[clause].len() {
                let mut payload = payload.clone();
                payload.clauses[clause][literal].positive =
                    !payload.clauses[clause][literal].positive;
                altered += 1;
                expect_rejection(
                    &mut tally,
                    &payload,
                    format!("{name}: clause {clause} literal {literal} flipped"),
                );
            }
        }
        for clause in 0..payload.clauses.len() {
            for literal in 0..payload.clauses[clause].len() {
                let variable = payload.clauses[clause][literal].variable;
                for new_variable in [(variable + 1) % vars, (variable + vars - 1) % vars] {
                    if new_variable == variable {
                        continue;
                    }
                    for positive in [false, true] {
                        let mut payload = payload.clone();
                        payload.clauses[clause][literal] = SatLiteral {
                            variable: new_variable,
                            positive,
                        };
                        altered += 1;
                        expect_rejection(
                            &mut tally,
                            &payload,
                            format!(
                                "{name}: clause {clause} literal {literal} moved to variable {new_variable}"
                            ),
                        );
                    }
                }
            }
        }
        for variable in 0..vars {
            for positive in [false, true] {
                let mut payload = payload.clone();
                payload
                    .clauses
                    .push(vec![SatLiteral { variable, positive }]);
                altered += 1;
                expect_rejection(
                    &mut tally,
                    &payload,
                    format!("{name}: extra unit over variable {variable}"),
                );
            }
        }
        for (wire_index, wire) in payload.wires.iter().enumerate() {
            let BitWire::And(left, right) = wire else {
                continue;
            };
            for slot in [0, 1] {
                let original = if slot == 0 { *left } else { *right };
                for target in 0..wire_count {
                    if target == original.wire {
                        continue;
                    }
                    let mut payload = payload.clone();
                    if let BitWire::And(left, right) = &mut payload.wires[wire_index] {
                        if slot == 0 {
                            left.wire = target;
                        } else {
                            right.wire = target;
                        }
                    }
                    altered += 1;
                    expect_rejection(
                        &mut tally,
                        &payload,
                        format!(
                            "{name}: wire {wire_index} {} operand moved to wire {target}",
                            if slot == 0 { "left" } else { "right" }
                        ),
                    );
                }
            }
        }
        for wire_index in gates_in(&payload) {
            for slot in [0, 1] {
                let mut payload = payload.clone();
                if let BitWire::And(left, right) = &mut payload.wires[wire_index] {
                    if slot == 0 {
                        left.negated = !left.negated;
                    } else {
                        right.negated = !right.negated;
                    }
                }
                altered += 1;
                expect_rejection(
                    &mut tally,
                    &payload,
                    format!(
                        "{name}: wire {wire_index} {} polarity flipped",
                        if slot == 0 { "left" } else { "right" }
                    ),
                );
            }
        }
        for root in 0..payload.roots.len() {
            if let BitRoot::Wire(lit) = payload.roots[root] {
                let mut payload = payload.clone();
                payload.roots[root] = BitRoot::Wire(WireLit {
                    negated: !lit.negated,
                    ..lit
                });
                altered += 1;
                expect_rejection(
                    &mut tally,
                    &payload,
                    format!("{name}: root {root} polarity flipped"),
                );
            }
        }
        for root in 0..payload.roots.len() {
            // The constant-true root emits no clause, so dropping it is
            // invisible to the gate-to-clause check by design.
            if matches!(payload.roots[root], BitRoot::True) {
                continue;
            }
            let mut payload = payload.clone();
            payload.roots.remove(root);
            altered += 1;
            expect_rejection(&mut tally, &payload, format!("{name}: root {root} dropped"));
        }
        for wire in 0..wire_count {
            for negated in [false, true] {
                let mut payload = payload.clone();
                payload.roots.push(BitRoot::Wire(WireLit { wire, negated }));
                altered += 1;
                expect_rejection(
                    &mut tally,
                    &payload,
                    format!("{name}: root over wire {wire} added"),
                );
            }
        }
        for i in 0..wire_count {
            for j in (i + 1)..wire_count {
                let mut payload = payload.clone();
                payload.var_of[j as usize] = payload.var_of[i as usize];
                altered += 1;
                expect_rejection(
                    &mut tally,
                    &payload,
                    format!("{name}: wires {i} and {j} share a variable"),
                );
            }
        }
        if payload.num_vars > 0 {
            let mut lowered = payload.clone();
            lowered.num_vars -= 1;
            altered += 1;
            expect_rejection(
                &mut tally,
                &lowered,
                format!("{name}: variable count lowered"),
            );
        }
        let mut raised = payload.clone();
        raised.num_vars += 1;
        altered += 1;
        expect_rejection(
            &mut tally,
            &raised,
            format!("{name}: variable count raised"),
        );
        for wire_index in gates_in(&payload) {
            let mut payload = payload.clone();
            payload.wires[wire_index] = BitWire::Input;
            altered += 1;
            expect_rejection(
                &mut tally,
                &payload,
                format!("{name}: gate {wire_index} turned into an input"),
            );
        }
        for (wire_index, wire) in payload.wires.iter().enumerate() {
            if !matches!(wire, BitWire::Input) {
                continue;
            }
            let mut others = Vec::new();
            for candidate in 0..wire_count {
                if candidate != wire_index as u32 {
                    others.push(candidate);
                }
                if others.len() == 2 {
                    break;
                }
            }
            if others.len() != 2 {
                continue;
            }
            let mut payload = payload.clone();
            payload.wires[wire_index] = BitWire::And(
                WireLit {
                    wire: others[0],
                    negated: false,
                },
                WireLit {
                    wire: others[1],
                    negated: false,
                },
            );
            altered += 1;
            expect_rejection(
                &mut tally,
                &payload,
                format!("{name}: input {wire_index} turned into a gate"),
            );
        }
        let gates = gates_in(&payload);
        if gates.len() >= 2 {
            let (first, second) = (gates[0], gates[1]);
            let mut payload = payload.clone();
            if let BitWire::And(left, _) = &mut payload.wires[first] {
                left.wire = second as u32;
            }
            if let BitWire::And(left, _) = &mut payload.wires[second] {
                left.wire = first as u32;
            }
            altered += 1;
            expect_rejection(
                &mut tally,
                &payload,
                format!("{name}: two-gate cycle between {first} and {second}"),
            );
        }
        if let Some(gate_index) = gates.first() {
            let mut payload = payload.clone();
            if let BitWire::And(left, _) = &mut payload.wires[*gate_index] {
                left.wire = wire_count;
            }
            altered += 1;
            expect_rejection(
                &mut tally,
                &payload,
                format!("{name}: operand reference out of range"),
            );
        }
        let mut payload = payload.clone();
        payload.roots.push(BitRoot::Wire(WireLit {
            wire: wire_count,
            negated: false,
        }));
        altered += 1;
        expect_rejection(
            &mut tally,
            &payload,
            format!("{name}: root reference out of range"),
        );
    }
    assert_eq!(
        tally.total(),
        altered,
        "every alteration must be rejected exactly once"
    );
    println!(
        "alterations: total={} identity={} wire_var_len={} operand_out={} root_out={} \
         cycle={} identical={} complementary={} beyond={} shared={} unused={} extra={} \
         duplicate={} missing_def={} missing_root={}",
        altered,
        tally.identity,
        tally.wire_variable_length,
        tally.operand_out_of_wires,
        tally.root_out_of_wires,
        tally.cycle,
        tally.identical,
        tally.complementary,
        tally.beyond_declared,
        tally.shared_variable,
        tally.unused_variable,
        tally.extra_clause,
        tally.duplicate_clause,
        tally.missing_definition,
        tally.missing_root_unit,
    );
}

fn input_count(graph: &CorpusGraph) -> usize {
    (1..graph.aig.node_count() as usize)
        .filter(|&node| matches!(graph.aig.node_kind(node as u32), NodeKind::Input))
        .count()
}

fn operand_value(lit: WireLit, wires: &[BitWire], memo: &mut Vec<Option<bool>>) -> bool {
    wire_value(lit.wire as usize, wires, memo) != lit.negated
}

/// A plain evaluator of the payload wire list: inputs come from the
/// assignment, gates fold their signed fanins. No producer or checker call.
fn wire_value(index: usize, wires: &[BitWire], memo: &mut Vec<Option<bool>>) -> bool {
    if let Some(value) = memo[index] {
        return value;
    }
    let value = match wires[index] {
        BitWire::Input => panic!("inputs are pre-assigned by the caller"),
        BitWire::And(left, right) => {
            operand_value(left, wires, memo) && operand_value(right, wires, memo)
        }
    };
    memo[index] = Some(value);
    value
}

#[test]
fn the_sat_engine_forces_every_gate_value_on_every_input_assignment() {
    let corpus = generate_corpus();
    let small: Vec<&CorpusGraph> = corpus
        .iter()
        .filter(|graph| input_count(graph) <= 6)
        .take(50)
        .collect();
    assert_eq!(
        small.len(),
        50,
        "the sweep needs 50 graphs of at most 6 inputs"
    );
    let mut assignments = 0usize;
    let mut unsat_assignments = 0usize;
    for graph in small.iter() {
        let payload = check_corpus_graph(graph);
        let inputs: Vec<usize> = payload
            .wires
            .iter()
            .enumerate()
            .filter(|&(_, wire)| matches!(wire, BitWire::Input))
            .map(|(index, _)| index)
            .collect();
        for assignment in 0..(1u32 << inputs.len()) {
            assignments += 1;
            let mut memo = vec![None; payload.wires.len()];
            for (position, &wire) in inputs.iter().enumerate() {
                memo[wire] = Some((assignment >> position) & 1 == 1);
            }
            let expected_sat = payload.roots.iter().all(|root| match root {
                BitRoot::True => true,
                BitRoot::False => false,
                BitRoot::Wire(lit) => {
                    wire_value(lit.wire as usize, &payload.wires, &mut memo) != lit.negated
                }
            });
            let mut solver = Solver::new(NoTheory);
            for _ in 0..payload.num_vars {
                solver.new_var();
            }
            for clause in &payload.clauses {
                let clause: Vec<Lit> = clause
                    .iter()
                    .map(|lit| Var(lit.variable).lit(!lit.positive))
                    .collect();
                solver.add_clause(&clause);
            }
            for (position, &wire) in inputs.iter().enumerate() {
                let bit = (assignment >> position) & 1 == 1;
                solver.add_clause(&[Var(payload.var_of[wire]).lit(!bit)]);
            }
            let result = solver.solve(&[], &mut || false);
            assert_eq!(
                result,
                if expected_sat {
                    SolveResult::Sat
                } else {
                    SolveResult::Unsat
                },
                "the solver must agree with the plain root evaluation"
            );
            if !expected_sat {
                unsat_assignments += 1;
                continue;
            }
            for (index, wire) in payload.wires.iter().enumerate() {
                if !matches!(wire, BitWire::And(..)) {
                    continue;
                }
                let expected = wire_value(index, &payload.wires, &mut memo);
                let actual =
                    solver.model_value(Var(payload.var_of[index]).lit(false)) == LBool::True;
                assert_eq!(
                    actual, expected,
                    "gate {index} must be forced to its evaluated value"
                );
            }
        }
    }
    println!(
        "soundness: graphs={} assignments={} unsat={}",
        small.len(),
        assignments,
        unsat_assignments
    );
}
use crate::certify::bitblast::AcceptedBitBlast;
/// The independent first-layer (operation) check, bridged from the real word
/// circuits. The word circuits are the source of honest inputs; the bridge to
/// the neutral payload, the layer-two check, and the layer-one operation
/// check all run on them.
use crate::certify::bitblast_ops::{check_bv_op, BvOp, BvOpRecord, BvResult};
use crate::engine::bitblast::{
    add, add_signed_overflow, add_unsigned_overflow, bvsge, bvsgt, bvsle, bvslt, bvuge, bvugt,
    bvule, bvult, distinct, div_signed_overflow, equal, input_word, mul_signed_overflow,
    mul_unsigned_overflow, multiply, neg_overflow, negate, sub, sub_signed_overflow,
    sub_unsigned_overflow, Word,
};

/// One honest word circuit: the operation, its operand words, and its result.
struct Built {
    aig: Aig<'static>,
    op: BvOp,
    operands: Vec<Word>,
    result_word: Option<Word>,
    result_pred: Option<AigLit>,
}

/// Build the real word circuit for a delivered operation at a width.
fn build_op(width: u32, op: BvOp) -> Built {
    let mut aig = Aig::new();
    let mut in_word = || input_word(&mut aig, width).expect("an honest input word");
    match op {
        BvOp::Not
        | BvOp::And
        | BvOp::Or
        | BvOp::Xor
        | BvOp::Nand
        | BvOp::Nor
        | BvOp::Xnor
        | BvOp::Comp
        | BvOp::Concat
        | BvOp::Extract
        | BvOp::Repeat
        | BvOp::ZeroExtend
        | BvOp::SignExtend
        | BvOp::RotateLeft
        | BvOp::RotateRight => panic!("shape and bitwise kinds have separate tests"),
        BvOp::Neg => {
            let a = in_word();
            let r = negate(&mut aig, &a).unwrap();
            Built {
                aig,
                op,
                operands: vec![a],
                result_word: Some(r),
                result_pred: None,
            }
        }
        BvOp::NegOv => {
            let a = in_word();
            let r = neg_overflow(&mut aig, &a);
            Built {
                aig,
                op,
                operands: vec![a],
                result_word: None,
                result_pred: Some(r),
            }
        }
        BvOp::Add => {
            let (a, b) = (in_word(), in_word());
            let r = add(&mut aig, &a, &b).expect("add");
            Built {
                aig,
                op,
                operands: vec![a, b],
                result_word: Some(r),
                result_pred: None,
            }
        }
        BvOp::Sub => {
            let (a, b) = (in_word(), in_word());
            let r = sub(&mut aig, &a, &b).expect("sub");
            Built {
                aig,
                op,
                operands: vec![a, b],
                result_word: Some(r),
                result_pred: None,
            }
        }
        BvOp::AddUOv => {
            let (a, b) = (in_word(), in_word());
            let r = add_unsigned_overflow(&mut aig, &a, &b).expect("unsigned addition overflow");
            Built {
                aig,
                op,
                operands: vec![a, b],
                result_word: None,
                result_pred: Some(r),
            }
        }
        BvOp::AddSOv => {
            let (a, b) = (in_word(), in_word());
            let r = add_signed_overflow(&mut aig, &a, &b).expect("signed addition overflow");
            Built {
                aig,
                op,
                operands: vec![a, b],
                result_word: None,
                result_pred: Some(r),
            }
        }
        BvOp::SubUOv => {
            let (a, b) = (in_word(), in_word());
            let r = sub_unsigned_overflow(&mut aig, &a, &b).expect("unsigned subtraction overflow");
            Built {
                aig,
                op,
                operands: vec![a, b],
                result_word: None,
                result_pred: Some(r),
            }
        }
        BvOp::SubSOv => {
            let (a, b) = (in_word(), in_word());
            let r = sub_signed_overflow(&mut aig, &a, &b).expect("signed subtraction overflow");
            Built {
                aig,
                op,
                operands: vec![a, b],
                result_word: None,
                result_pred: Some(r),
            }
        }
        BvOp::Ult => {
            let (a, b) = (in_word(), in_word());
            let r = bvult(&mut aig, &a, &b).expect("unsigned less-than");
            Built {
                aig,
                op,
                operands: vec![a, b],
                result_word: None,
                result_pred: Some(r),
            }
        }
        BvOp::Ule => {
            let (a, b) = (in_word(), in_word());
            let r = bvule(&mut aig, &a, &b).expect("unsigned less-or-equal");
            Built {
                aig,
                op,
                operands: vec![a, b],
                result_word: None,
                result_pred: Some(r),
            }
        }
        BvOp::Ugt => {
            let (a, b) = (in_word(), in_word());
            let r = bvugt(&mut aig, &a, &b).expect("unsigned greater-than");
            Built {
                aig,
                op,
                operands: vec![a, b],
                result_word: None,
                result_pred: Some(r),
            }
        }
        BvOp::Uge => {
            let (a, b) = (in_word(), in_word());
            let r = bvuge(&mut aig, &a, &b).expect("unsigned greater-or-equal");
            Built {
                aig,
                op,
                operands: vec![a, b],
                result_word: None,
                result_pred: Some(r),
            }
        }
        BvOp::Slt => {
            let (a, b) = (in_word(), in_word());
            let r = bvslt(&mut aig, &a, &b).expect("signed less-than");
            Built {
                aig,
                op,
                operands: vec![a, b],
                result_word: None,
                result_pred: Some(r),
            }
        }
        BvOp::Sle => {
            let (a, b) = (in_word(), in_word());
            let r = bvsle(&mut aig, &a, &b).expect("signed less-or-equal");
            Built {
                aig,
                op,
                operands: vec![a, b],
                result_word: None,
                result_pred: Some(r),
            }
        }
        BvOp::Sgt => {
            let (a, b) = (in_word(), in_word());
            let r = bvsgt(&mut aig, &a, &b).expect("signed greater-than");
            Built {
                aig,
                op,
                operands: vec![a, b],
                result_word: None,
                result_pred: Some(r),
            }
        }
        BvOp::Sge => {
            let (a, b) = (in_word(), in_word());
            let r = bvsge(&mut aig, &a, &b).expect("signed greater-or-equal");
            Built {
                aig,
                op,
                operands: vec![a, b],
                result_word: None,
                result_pred: Some(r),
            }
        }
        BvOp::Equal => {
            let (a, b) = (in_word(), in_word());
            let r = equal(&mut aig, &a, &b).expect("equal");
            Built {
                aig,
                op,
                operands: vec![a, b],
                result_word: None,
                result_pred: Some(r),
            }
        }
        BvOp::Distinct => {
            let words = vec![in_word(), in_word(), in_word()];
            let r = distinct(&mut aig, &words).expect("distinct");
            Built {
                aig,
                op,
                operands: words,
                result_word: None,
                result_pred: Some(r),
            }
        }
        BvOp::Udiv | BvOp::Urem | BvOp::Sdiv | BvOp::Srem | BvOp::Smod => {
            panic!("division recipes live in their own test harness")
        }
        BvOp::Shl | BvOp::Lshr | BvOp::Ashr => {
            panic!("shift recipes live in their own test harness")
        }
        BvOp::Mul => {
            let (a, b) = (in_word(), in_word());
            let r = multiply(&mut aig, &a, &b).expect("multiply");
            Built {
                aig,
                op,
                operands: vec![a, b],
                result_word: Some(r),
                result_pred: None,
            }
        }
        BvOp::MulUOv => {
            let (a, b) = (in_word(), in_word());
            let r =
                mul_unsigned_overflow(&mut aig, &a, &b).expect("unsigned multiplication overflow");
            Built {
                aig,
                op,
                operands: vec![a, b],
                result_word: None,
                result_pred: Some(r),
            }
        }
        BvOp::MulSOv => {
            let (a, b) = (in_word(), in_word());
            let r = mul_signed_overflow(&mut aig, &a, &b).expect("signed multiplication overflow");
            Built {
                aig,
                op,
                operands: vec![a, b],
                result_word: None,
                result_pred: Some(r),
            }
        }
        BvOp::DivSOv => {
            let (a, b) = (in_word(), in_word());
            let r = div_signed_overflow(&mut aig, &a, &b).expect("signed division overflow");
            Built {
                aig,
                op,
                operands: vec![a, b],
                result_word: None,
                result_pred: Some(r),
            }
        }
    }
}

/// Map each AIG node to its payload wire index, in node order, for the nodes in
/// the lowered cone. Mirrors the bridge's wire assignment.
fn node_to_wire(aig: &Aig, lowered: &LoweredAig) -> Vec<Option<u32>> {
    let node_count = aig.node_count() as usize;
    let mut map = vec![None; node_count];
    let mut wire = 0u32;
    for (offset, slot) in map[1..].iter_mut().enumerate() {
        if lowered
            .lit_of(AigLit::of((offset + 1) as u32, false))
            .is_some()
        {
            *slot = Some(wire);
            wire += 1;
        }
    }
    map
}

/// Convert an AIG literal to the neutral wire reference the record uses.
fn aiglit_to_wire(lit: AigLit, map: &[Option<u32>]) -> WireLit {
    let wire = map[lit.node() as usize].expect("an operand or result bit is in the cone");
    WireLit {
        wire,
        negated: lit.negated(),
    }
}

/// The constant false result of a width-one circuit has no wire in the
/// lowered cone; this payload carries one gate cone over the two operand
/// inputs that functionally computes it, honest to the gate check: every
/// gate is a fresh variable with its three definition clauses, and the
/// constant false root carries the empty clause.
fn false_cone_payload() -> BitBlast<u32> {
    let lit = |wire: u32, positive: bool| SatLiteral {
        variable: wire,
        positive,
    };
    let gates = [
        (
            2u32,
            WireLit {
                wire: 0,
                negated: true,
            },
            WireLit {
                wire: 1,
                negated: true,
            },
        ),
        (
            3u32,
            WireLit {
                wire: 0,
                negated: true,
            },
            WireLit {
                wire: 1,
                negated: false,
            },
        ),
        (
            4u32,
            WireLit {
                wire: 3,
                negated: true,
            },
            WireLit {
                wire: 2,
                negated: true,
            },
        ),
        (
            5u32,
            WireLit {
                wire: 0,
                negated: false,
            },
            WireLit {
                wire: 4,
                negated: true,
            },
        ),
    ];
    let mut clauses = Vec::new();
    for (gate, left, right) in gates {
        clauses.push(vec![lit(gate, false), lit(left.wire, !left.negated)]);
        clauses.push(vec![lit(gate, false), lit(right.wire, !right.negated)]);
        clauses.push(vec![
            lit(gate, true),
            lit(left.wire, left.negated),
            lit(right.wire, right.negated),
        ]);
    }
    clauses.push(vec![]);
    BitBlast {
        wires: vec![
            BitWire::Input,
            BitWire::Input,
            BitWire::And(gates[0].1, gates[0].2),
            BitWire::And(gates[1].1, gates[1].2),
            BitWire::And(gates[2].1, gates[2].2),
            BitWire::And(gates[3].1, gates[3].2),
        ],
        identities: vec![100, 101, 102, 103, 104, 105],
        var_of: vec![0, 1, 2, 3, 4, 5],
        roots: vec![BitRoot::False],
        clauses: clauses.into(),
        num_vars: 6,
    }
}

/// The honest payload, its layer-two token, and the operation record, all
/// derived from one real word circuit.
struct Checked {
    payload: BitBlast<u32>,
    token: AcceptedBitBlast<u32>,
    record: BvOpRecord<u32>,
}

fn check_op_circuit(built: &Built) -> Checked {
    let aig = &built.aig;
    let op = built.op;
    let operands = &built.operands;
    let result_word = &built.result_word;
    let result_pred = &built.result_pred;
    let constant_false_predicate = built.result_pred == Some(AigLit::FALSE);
    let roots: Vec<AigLit> = if let Some(w) = result_word {
        (0..w.width() as usize).map(|i| w.bit(i)).collect()
    } else {
        vec![result_pred.expect("a predicate result")]
    };
    if constant_false_predicate {
        let payload = false_cone_payload();
        let token = check_bit_blast(&payload).expect("the second layer accepts the honest payload");
        let record = BvOpRecord {
            op,
            width: operands[0].width(),
            operands: vec![
                vec![WireLit {
                    wire: 0,
                    negated: false,
                }],
                vec![WireLit {
                    wire: 1,
                    negated: false,
                }],
            ],
            result: BvResult::Predicate(WireLit {
                wire: 5,
                negated: false,
            }),
            ident: 0,
        };
        check_bv_op(&token, &record).expect("the first layer accepts the honest record");
        return Checked {
            payload,
            token,
            record,
        };
    }
    let lowered = lower_all(aig, &roots);
    let map = node_to_wire(aig, &lowered);
    let payload = bridge(aig, &lowered);
    let token = check_bit_blast(&payload).expect("the second layer accepts the honest payload");
    let width = operands[0].width();
    let op_operands: Vec<Vec<WireLit>> = operands
        .iter()
        .map(|w| {
            (0..w.width() as usize)
                .map(|i| aiglit_to_wire(w.bit(i), &map))
                .collect()
        })
        .collect();
    let result = if let Some(w) = result_word {
        BvResult::Word(
            (0..w.width() as usize)
                .map(|i| aiglit_to_wire(w.bit(i), &map))
                .collect(),
        )
    } else {
        BvResult::Predicate(aiglit_to_wire(
            result_pred.expect("a predicate result"),
            &map,
        ))
    };
    let record = BvOpRecord {
        op,
        width,
        operands: op_operands,
        result,
        ident: 0,
    };
    check_bv_op(&token, &record).expect("the first layer accepts the honest record");
    Checked {
        payload,
        token,
        record,
    }
}

#[test]
fn every_delivered_operation_is_accepted_at_every_width() {
    let delivered = delivered_ops();
    let mut accepted = 0;
    for width in 1..=4u32 {
        for op in delivered {
            let built = build_op(width, op);
            check_op_circuit(&built);
            accepted += 1;
        }
    }
    assert_eq!(accepted, 88, "22 operations at widths 1 to 4");
}
fn delivered_ops() -> [BvOp; 22] {
    [
        BvOp::Neg,
        BvOp::Add,
        BvOp::Sub,
        BvOp::Equal,
        BvOp::Distinct,
        BvOp::Ult,
        BvOp::Ule,
        BvOp::Ugt,
        BvOp::Uge,
        BvOp::Slt,
        BvOp::Sle,
        BvOp::Sgt,
        BvOp::Sge,
        BvOp::NegOv,
        BvOp::AddUOv,
        BvOp::AddSOv,
        BvOp::SubUOv,
        BvOp::SubSOv,
        BvOp::Mul,
        BvOp::MulUOv,
        BvOp::MulSOv,
        BvOp::DivSOv,
    ]
}

/// The running tally of the wrong-circuit sweep: every altered record is
/// either rejected or accepted because it is the same function.
struct Tally {
    altered: usize,
    rejected: usize,
    accepted: usize,
    notes: Vec<String>,
}

impl Tally {
    fn check(&mut self, token: &AcceptedBitBlast<u32>, record: &BvOpRecord<u32>, note: String) {
        self.altered += 1;
        if check_bv_op(token, record).is_ok() {
            self.accepted += 1;
            self.notes.push(note);
        } else {
            self.rejected += 1;
        }
    }
}

#[test]
fn every_wrong_circuit_is_rejected_or_the_same_function() {
    let mut tally = Tally {
        altered: 0,
        rejected: 0,
        accepted: 0,
        notes: Vec::new(),
    };
    for width in 2..=4u32 {
        for op in delivered_ops() {
            let built = build_op(width, op);
            let checked = check_op_circuit(&built);
            let token = &checked.token;
            let record = &checked.record;
            let wire_count = checked.payload.wires.len();

            // (a) claim a different same-shape operation on the same circuit.
            for other in delivered_ops() {
                if other == op || other.word_result() != op.word_result() {
                    continue;
                }
                let mut r = record.clone();
                r.op = other;
                tally.check(
                    token,
                    &r,
                    format!("(a) {op:?} claimed as {other:?} @ w{width}"),
                );
            }

            // (b) reverse the bit order of the first operand; of the result.
            {
                let mut r = record.clone();
                r.operands[0].reverse();
                tally.check(
                    token,
                    &r,
                    format!("(b) {op:?} operand 0 reversed @ w{width}"),
                );
            }
            if let BvResult::Word(bits) = &record.result {
                if bits.len() > 1 {
                    let mut r = record.clone();
                    r.result = BvResult::Word(bits.iter().cloned().rev().collect());
                    tally.check(token, &r, format!("(b) {op:?} result reversed @ w{width}"));
                }
            }

            // (c) swap the first two operands.
            if record.operands.len() >= 2 {
                let mut r = record.clone();
                r.operands.swap(0, 1);
                tally.check(token, &r, format!("(c) {op:?} operands swapped @ w{width}"));
            }

            // (d) flip the polarity of each single result bit; of each single operand bit.
            match &record.result {
                BvResult::Word(bits) => {
                    for i in 0..bits.len() {
                        let mut r = record.clone();
                        if let BvResult::Word(b) = &mut r.result {
                            b[i].negated ^= true;
                        }
                        tally.check(
                            token,
                            &r,
                            format!("(d) {op:?} result bit {i} flipped @ w{width}"),
                        );
                    }
                }
                BvResult::Predicate(p) => {
                    let mut r = record.clone();
                    r.result = BvResult::Predicate(WireLit {
                        wire: p.wire,
                        negated: !p.negated,
                    });
                    tally.check(
                        token,
                        &r,
                        format!("(d) {op:?} predicate flipped @ w{width}"),
                    );
                }
            }
            for o in 0..record.operands.len() {
                for i in 0..record.operands[o].len() {
                    let mut r = record.clone();
                    r.operands[o][i].negated ^= true;
                    tally.check(
                        token,
                        &r,
                        format!("(d) {op:?} operand {o} bit {i} flipped @ w{width}"),
                    );
                }
            }

            // (e) replace each result bit by each other wire of the payload.
            match &record.result {
                BvResult::Word(bits) => {
                    for i in 0..bits.len() {
                        for j in 0..wire_count {
                            if j as u32 == bits[i].wire {
                                continue;
                            }
                            let mut r = record.clone();
                            if let BvResult::Word(b) = &mut r.result {
                                b[i] = WireLit {
                                    wire: j as u32,
                                    negated: false,
                                };
                            }
                            tally.check(
                                token,
                                &r,
                                format!("(e) {op:?} result bit {i} -> wire {j} @ w{width}"),
                            );
                        }
                    }
                }
                BvResult::Predicate(p) => {
                    for j in 0..wire_count {
                        if j as u32 == p.wire {
                            continue;
                        }
                        let mut r = record.clone();
                        r.result = BvResult::Predicate(WireLit {
                            wire: j as u32,
                            negated: false,
                        });
                        tally.check(
                            token,
                            &r,
                            format!("(e) {op:?} predicate -> wire {j} @ w{width}"),
                        );
                    }
                }
            }

            // (f) claim width w-1 or w+1 with the same lists.
            for claimed in [width - 1, width + 1] {
                let mut r = record.clone();
                r.width = claimed;
                tally.check(token, &r, format!("(f) {op:?} width {claimed} @ w{width}"));
            }

            // (g) point one operand bit at a wire outside the payload.
            {
                let mut r = record.clone();
                r.operands[0][0].wire = wire_count as u32;
                tally.check(
                    token,
                    &r,
                    format!("(g) {op:?} operand bit -> wire {wire_count} @ w{width}"),
                );
            }

            // (h) claim the low bits of the multiply circuit's product as a
            // multiply at a smaller width: a product bit depends only on the
            // operand bits up to its own index, so the low half computes the
            // smaller-width product of the low halves.
            if op == BvOp::Mul {
                for claimed in 1..width {
                    let mut r = record.clone();
                    r.width = claimed;
                    for operand in r.operands.iter_mut() {
                        operand.truncate(claimed as usize);
                    }
                    if let BvResult::Word(bits) = &mut r.result {
                        bits.truncate(claimed as usize);
                    }
                    tally.check(
                        token,
                        &r,
                        format!("(h) Mul low {claimed} bits claimed as Mul @ w{width}"),
                    );
                }
            }
        }
    }

    println!(
        "op-alteration matrix: altered={} rejected={} accepted={}",
        tally.altered, tally.rejected, tally.accepted
    );
    for note in &tally.notes {
        println!("  accepted: {note}");
    }

    let commutative = [
        "Add", "Equal", "Distinct", "AddUOv", "AddSOv", "Mul", "MulUOv", "MulSOv",
    ];
    for note in &tally.notes {
        let expected = if let Some(rest) = note.strip_prefix("(c) ") {
            let op = rest.split_whitespace().next().unwrap_or("");
            commutative.contains(&op)
        } else if let Some(rest) = note.strip_prefix("(a) ") {
            rest.starts_with("Ult claimed as SubUOv") || rest.starts_with("SubUOv claimed as Ult")
        } else if note.starts_with("(d) MulUOv operand 0 bit 0 flipped @ w2")
            || note.starts_with("(d) MulUOv operand 1 bit 0 flipped @ w2")
        {
            // At width two the unsigned multiplication overflow is "both
            // operands at least two", so it does not see either bit zero.
            true
        } else if note.starts_with("(e) MulUOv predicate -> wire 6 @ w2") {
            // At width two the payload carries the partial-product node
            // `a1 AND b1`, which computes the same function as the overflow.
            true
        } else {
            note.starts_with("(h) ")
        };
        assert!(
            expected,
            "an accepted alteration has no same-function reason: {note}"
        );
    }
    assert_eq!(
        tally.accepted, 39,
        "24 commutative swaps, 6 unsigned-less-than/subtraction-overflow cross-claims, 2 \
         width-two overflow bit-zero flips, 1 width-two same-function wire, and 6 low-half \
         multiply claims at widths 2, 3, 4"
    );
    assert_eq!(tally.rejected + tally.accepted, tally.altered);
}

/// The complete set of (real, claimed, width) rows for which the operation
/// check accepts the honest circuit of `real` when the record claims
/// `claimed`: the two operations agree on every operand assignment at that
/// width. Width one is the coarse case: its single bit value one is the
/// negative one, so the signed and unsigned orders are reversed and several
/// overflow predicates coincide.
const SAME_FUNCTION_TABLE: [(BvOp, BvOp, u32); 38] = [
    (BvOp::Add, BvOp::Sub, 1),
    (BvOp::AddSOv, BvOp::AddUOv, 1),
    (BvOp::AddSOv, BvOp::DivSOv, 1),
    (BvOp::AddSOv, BvOp::MulSOv, 1),
    (BvOp::AddUOv, BvOp::AddSOv, 1),
    (BvOp::AddUOv, BvOp::DivSOv, 1),
    (BvOp::AddUOv, BvOp::MulSOv, 1),
    (BvOp::DivSOv, BvOp::AddSOv, 1),
    (BvOp::DivSOv, BvOp::AddUOv, 1),
    (BvOp::DivSOv, BvOp::MulSOv, 1),
    (BvOp::MulSOv, BvOp::AddSOv, 1),
    (BvOp::MulSOv, BvOp::AddUOv, 1),
    (BvOp::MulSOv, BvOp::DivSOv, 1),
    (BvOp::Sge, BvOp::Ule, 1),
    (BvOp::Sgt, BvOp::SubSOv, 1),
    (BvOp::Sgt, BvOp::SubUOv, 1),
    (BvOp::Sgt, BvOp::Ult, 1),
    (BvOp::Sle, BvOp::Uge, 1),
    (BvOp::Slt, BvOp::Ugt, 1),
    (BvOp::Sub, BvOp::Add, 1),
    (BvOp::SubSOv, BvOp::Sgt, 1),
    (BvOp::SubSOv, BvOp::SubUOv, 1),
    (BvOp::SubSOv, BvOp::Ult, 1),
    (BvOp::SubUOv, BvOp::Sgt, 1),
    (BvOp::SubUOv, BvOp::SubSOv, 1),
    (BvOp::SubUOv, BvOp::Ult, 1),
    (BvOp::Uge, BvOp::Sle, 1),
    (BvOp::Ugt, BvOp::Slt, 1),
    (BvOp::Ule, BvOp::Sge, 1),
    (BvOp::Ult, BvOp::Sgt, 1),
    (BvOp::Ult, BvOp::SubSOv, 1),
    (BvOp::Ult, BvOp::SubUOv, 1),
    (BvOp::SubUOv, BvOp::Ult, 2),
    (BvOp::Ult, BvOp::SubUOv, 2),
    (BvOp::SubUOv, BvOp::Ult, 3),
    (BvOp::Ult, BvOp::SubUOv, 3),
    (BvOp::SubUOv, BvOp::Ult, 4),
    (BvOp::Ult, BvOp::SubUOv, 4),
];

/// Every same-shape cross-claim the operation check accepts on every honest
/// circuit at every width is exactly one row of the pinned table; a new
/// coincidence or a lost one turns the test red.
#[test]
fn every_same_function_claim_is_in_the_pinned_table() {
    let mut accepted = Vec::new();
    for width in 1..=4u32 {
        for real in delivered_ops() {
            let built = build_op(width, real);
            let checked = check_op_circuit(&built);
            for claimed in delivered_ops() {
                if claimed == real {
                    continue;
                }
                let mut r = checked.record.clone();
                r.op = claimed;
                if check_bv_op(&checked.token, &r).is_ok() {
                    accepted.push((real, claimed, width));
                }
            }
        }
    }
    assert_eq!(
        accepted.len(),
        SAME_FUNCTION_TABLE.len(),
        "the accepted cross-claims must number exactly the pinned rows"
    );
    for triple in &accepted {
        assert!(
            SAME_FUNCTION_TABLE.contains(triple),
            "an accepted cross-claim is not a pinned row: ({:?}, {:?}, {})",
            triple.0,
            triple.1,
            triple.2
        );
    }
    for triple in SAME_FUNCTION_TABLE {
        assert!(
            accepted.contains(&triple),
            "a pinned row was not accepted: ({:?}, {:?}, {})",
            triple.0,
            triple.1,
            triple.2
        );
    }
}

#[test]
fn controlled_construction_stops_inside_one_word_operation() {
    let reads = Rc::new(Cell::new(0));
    let clock = Rc::clone(&reads);
    let control = CheckControl::with_test_clock(
        &CheckLimits {
            timeout: Some(Duration::from_secs(1)),
            cancellation: None,
        },
        move || {
            clock.set(clock.get() + 1);
            if clock.get() >= 2 {
                Duration::from_secs(1)
            } else {
                Duration::ZERO
            }
        },
    );
    let mut aig = Aig::controlled(&control);
    let left = crate::engine::bitblast::input_word(&mut aig, 128).unwrap();
    let right = crate::engine::bitblast::input_word(&mut aig, 128).unwrap();
    let _ = crate::engine::bitblast::multiply(&mut aig, &left, &right).unwrap();
    let stopped = Err(AigError::Stopped(StopReason::TimedOut));
    assert_eq!(aig.check(), stopped);
    let count = aig.node_count();
    assert!(count <= 257);
    assert_eq!(aig.new_input(), AigLit::FALSE);
    assert_eq!(aig.node_count(), count);
    let fresh = CheckControl::new(&CheckLimits::default());
    assert!(matches!(
        aig.lower(&[], &AigBudget::CONTROLLED, &fresh),
        Err(AigError::Stopped(StopReason::TimedOut))
    ));
}
