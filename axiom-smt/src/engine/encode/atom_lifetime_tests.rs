use super::*;
use crate::engine::encode::retained_continuation::{
    complete_append, complete_scope_change, PopFailure,
};
use crate::engine::ir::AtomKind;
use crate::engine::lit::LBool;

struct CachedOwner<'a>(RetainedEngine<RetainedCheckingCertificate<'a>>);

impl<'a> std::ops::Deref for CachedOwner<'a> {
    type Target = RetainedEngine<RetainedCheckingCertificate<'a>>;
    fn deref(&self) -> &Self::Target {
        &self.0
    }
}

impl std::ops::DerefMut for CachedOwner<'_> {
    fn deref_mut(&mut self) -> &mut Self::Target {
        &mut self.0
    }
}

impl<'a> EngineOwner<RetainedCheckingCertificate<'a>> for CachedOwner<'a> {
    const RETAIN: bool = true;
    type EqualityTerm = crate::engine::ir::IrId;
    type RecipeCursor<'cursor> = crate::engine::retained::RetainedCursor<'cursor>;
    type Retention = RetainedTables;
    fn equality_term(dag: &Dag, id: u32) -> Self::EqualityTerm {
        dag.ir_id(id)
    }
}

fn atom_lifetime_owner<'a>(
    snapshot: &'a QuerySnapshot,
    control: &'a CheckControl,
    dag: &'a Dag,
) -> RetainedEngine<RetainedCheckingCertificate<'a>> {
    atom_lifetime_owner_in_scope(snapshot, control, dag, false)
}

fn atom_lifetime_owner_in_scope<'a>(
    snapshot: &'a QuerySnapshot,
    control: &'a CheckControl,
    dag: &'a Dag,
    scoped_definitions: bool,
) -> RetainedEngine<RetainedCheckingCertificate<'a>> {
    let initial = checked_producer_with_retention::<RetainedTables>(snapshot, control, dag);
    let original = initial.engine.0;
    let mut owner = RetainedEngine::from_solver(original.solver, original.true_lit);
    owner.funcs = original.funcs;
    owner.next_func = original.next_func;
    owner.bool_atoms = original.bool_atoms;
    owner.theory_atom = original.theory_atom;
    owner.equalities = original
        .equalities
        .into_iter()
        .map(|(key, value)| {
            (
                key,
                crate::engine::retained::EncodedEquality {
                    lit: value.lit,
                    terms: (dag.ir_id(value.terms.0), dag.ir_id(value.terms.1)),
                },
            )
        })
        .collect();
    assert!(owner.bind_identity(snapshot));
    owner.solver.freeze_var(owner.true_lit.var());
    owner.initialized = true;
    let mut encoder = Encoder::scratch(
        snapshot,
        dag,
        CachedOwner(owner),
        initial.local_artifact,
        initial.assumption_artifact,
        initial.assertion_artifacts,
        initial.candidate,
    );
    if scoped_definitions {
        encoder.local_artifact = *encoder.assertion_artifacts.last().unwrap();
    }
    encoder.recipe_start.control = Some(control);
    encoder.compute_polarity();
    encoder.compute_assumption_dependencies();
    assert!(encoder.emit_certificate_inputs());
    encoder.encode_projection(control).unwrap();
    for index in 0..dag.assertions.len() {
        let assertion = snapshot.assertions()[index].id;
        let artifact = encoder.assertion_artifacts[index];
        let metadata = encoder.solver.artifact_metadata(artifact).unwrap();
        encoder.engine.occurrence_clauses = Some(Vec::new());
        encoder
            .certified_assertion(
                dag.assertions[index],
                InputOccurrence::Assertion(assertion),
                artifact,
                &metadata,
            )
            .unwrap();
        let clauses = encoder
            .engine
            .occurrence_clauses
            .take()
            .unwrap()
            .into_boxed_slice();
        let mut roots = vec![artifact];
        for clause in &clauses {
            roots.extend(
                encoder
                    .solver
                    .encoding_clause_coverage(snapshot, clause, artifact, control)
                    .unwrap()
                    .unwrap(),
            );
        }
        let coverage = encoder
            .solver
            .compose_encoding_roots(snapshot, &roots, control)
            .unwrap();
        encoder.engine.occurrences.insert(
            assertion,
            crate::engine::retained::AssertionCoverage {
                term: dag.ir_id(dag.assertions[index]),
                scope: ScopeToken::for_assertion(snapshot, assertion).unwrap(),
                artifact,
                recipe: clauses.clone(),
                clauses,
                coverage,
                coverage_recipe: coverage,
            },
        );
    }
    for (ordinal, &(term, _)) in dag.assumption_terms.iter().enumerate() {
        encoder
            .certified_root(
                term,
                InputOccurrence::Assumption(ordinal as u32),
                encoder.assumption_artifact,
                dag.assumption_metadata(ordinal),
            )
            .unwrap();
    }
    encoder.try_symmetry_breaking().unwrap();
    encoder.assert_implied_equalities().unwrap();
    let mut activation = encoder.solver.certificate.activation_prefix();
    activation.extend(encoder.assumption_lits());
    encoder.bind_certificate_nodes();
    assert!(matches!(
        encoder.solver.solve(&activation, &mut || false),
        SolveResult::Sat
    ));
    assert!(encoder.solver.certificate.ready_for_search());
    encoder.engine.0
}

fn atom_lifetime_result<'old, 'new, T>(result: Result<T, PopFailure<'old, 'new>>) -> T {
    match result {
        Ok(value) => value,
        Err(PopFailure::Search(error)) => panic!("atom lifetime search: {error:?}"),
        Err(PopFailure::Continuation(ContinuationRefusal::Consumed(error))) => {
            panic!("atom lifetime consumed: {error:?}")
        }
        Err(PopFailure::Continuation(ContinuationRefusal::Reusable { reason, .. })) => {
            panic!("atom lifetime reusable: {reason:?}")
        }
    }
}

fn scoped_atom_variable(
    owner: &RetainedEngine<RetainedCheckingCertificate<'_>>,
    snapshot: &QuerySnapshot,
) -> Var {
    let term = snapshot.assertions().last().unwrap().term;
    let view = snapshot.term(term).unwrap();
    let kind = if view.operator == Operator::Equal {
        let left = snapshot.ir_id(view.arguments[0]).unwrap();
        let right = snapshot.ir_id(view.arguments[1]).unwrap();
        if left < right {
            AtomKind::Equality(left, right)
        } else {
            AtomKind::Equality(right, left)
        }
    } else {
        AtomKind::Boolean(snapshot.ir_id(term).unwrap())
    };
    owner
        .solver
        .theory()
        .producers_by_variable()
        .into_iter()
        .find_map(|(variable, (producer, _))| (producer == kind).then_some(variable))
        .unwrap()
}

fn retired_scoped_atom(script: &str, suffix: &str) {
    let (mut session, first, control) = prepared_script(script);
    let dag = Dag::build(&first, &control).unwrap();
    let owner = atom_lifetime_owner(&first, &control, &dag);
    let variable = scoped_atom_variable(&owner, &first);
    let retired = match continue_checked(owner, fresh(&first, &control), &first, &control) {
        Ok(retired) => retired,
        Err(_) => panic!("first atom owner must retire"),
    };
    let (second, _) = append_prepared(&mut session, suffix);
    let completed = atom_lifetime_result(complete_scope_change(
        retired,
        &second,
        &control,
        &mut EngineStats::default(),
    ));
    assert!(matches!(completed.answer, EngineAnswer::Sat(_)));
    let current = completed.retired.owner();
    assert!(current
        .bool_atoms
        .iter()
        .all(|literal| *literal == NO_LIT || literal.var() != variable));
    assert!(current
        .equalities
        .values()
        .all(|equality| equality.lit.var() != variable));
    assert!(current
        .projections
        .values()
        .all(|projection| projection.lit == NO_LIT || projection.lit.var() != variable));
    let solver = &current.solver;
    assert!(!solver
        .current_theory_variables()
        .any(|current| current == variable));
    assert!(solver.theory().local_atoms(variable).is_empty());
    assert!(!solver
        .theory()
        .producers_by_variable()
        .contains_key(&variable));
    assert_eq!(solver.model_value(variable.pos()), LBool::Undef);
    assert_eq!(
        solver.theory().certificate_atom_node_for_test(variable).0,
        u32::MAX
    );
    assert!(matches!(
        solve(&second, &control, &mut EngineStats::default()),
        EngineAnswer::Sat(_)
    ));
}

const BOOLEAN_SCOPE: &str = "(set-logic QF_UF)(declare-sort U 0)(declare-const a U)(declare-fun predicate (U) Bool)(declare-const p Bool)(assert p)(push 1)(assert (predicate a))(check-sat)";
const BOOLEAN_POP: &str = "(pop 1)(push 1)(assert p)(check-sat)";

#[test]
fn checked_scope_change_retires_absent_boolean_atom() {
    retired_scoped_atom(BOOLEAN_SCOPE, BOOLEAN_POP);
}

#[test]
fn checked_scope_change_retires_absent_equality_atom() {
    retired_scoped_atom("(set-logic QF_UF)(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-fun f (U) U)(declare-const p Bool)(assert p)(push 1)(assert (= (f a) b))(check-sat)", BOOLEAN_POP);
}

#[test]
fn checked_scope_change_retires_absent_definition_instance() {
    retired_scoped_atom("(set-logic QF_UF)(declare-sort U 0)(declare-const a U)(declare-fun f (U) U)(declare-fun predicate (U) Bool)(define-fun instance ((x U)) Bool (predicate (f x)))(declare-const p Bool)(assert p)(push 1)(assert (instance a))(check-sat)", BOOLEAN_POP);
}

#[test]
fn checked_scope_change_reappearance_introduces_a_new_atom() {
    let (mut session, first, control) = prepared_script(BOOLEAN_SCOPE);
    let dag = Dag::build(&first, &control).unwrap();
    let owner = atom_lifetime_owner(&first, &control, &dag);
    let old = scoped_atom_variable(&owner, &first);
    let retired = match continue_checked(owner, fresh(&first, &control), &first, &control) {
        Ok(retired) => retired,
        Err(_) => panic!("first owner must retire"),
    };
    let (second, _) = append_prepared(&mut session, BOOLEAN_POP);
    let completed = atom_lifetime_result(complete_scope_change(
        retired,
        &second,
        &control,
        &mut EngineStats::default(),
    ));
    let (third, _) = append_prepared(&mut session, "(assert (predicate a))(check-sat)");
    let retired = match continue_checked(
        completed.retired.into_owner(),
        fresh(&third, &control),
        &third,
        &control,
    ) {
        Ok(retired) => retired,
        Err(_) => panic!("reappearance owner must retire"),
    };
    let completed =
        complete_append(retired, &third, &control, &mut EngineStats::default()).unwrap();
    assert!(matches!(completed.answer, EngineAnswer::Sat(_)));
    let new = scoped_atom_variable(completed.retired.owner(), &third);
    assert_ne!(old, new);
    assert_eq!(
        completed.retired.owner().solver.model_value(old.pos()),
        LBool::Undef
    );
    assert!(completed
        .retired
        .owner()
        .solver
        .certificate
        .ready_for_search());
}

#[test]
fn checked_scope_change_detached_atom_cannot_propagate_or_explain() {
    let script = "(set-logic QF_UF)(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-const c U)(declare-fun f (U) U)(declare-fun predicate (U) Bool)(declare-const p Bool)(assert p)(push 1)(assert (predicate (f a)))(check-sat)";
    let (mut session, first, control) = prepared_script(script);
    let dag = Dag::build(&first, &control).unwrap();
    let mut owner = atom_lifetime_owner(&first, &control, &dag);
    let old = scoped_atom_variable(&owner, &first);
    let requests = owner
        .solver
        .theory_mut()
        .observe_bound_certificate_requests();
    let retired = match continue_checked(owner, fresh(&first, &control), &first, &control) {
        Ok(retired) => retired,
        Err(_) => panic!("first owner must retire"),
    };
    let (second, _) = append_prepared(&mut session, "(pop 1)(push 1)(assert (= (f a) b))(assert (predicate b))(assert (= b (f c)))(assert (not (predicate (f c))))(check-sat)");
    let completed = atom_lifetime_result(complete_scope_change(
        retired,
        &second,
        &control,
        &mut EngineStats::default(),
    ));
    assert!(matches!(completed.answer, EngineAnswer::Unsat(_)));
    assert!(matches!(
        solve(&second, &control, &mut EngineStats::default()),
        EngineAnswer::Unsat(_)
    ));
    let solver = &completed.retired.owner().solver;
    assert_eq!(solver.model_value(old.pos()), LBool::Undef);
    assert!(!solver
        .current_theory_variables()
        .any(|current| current == old));
    assert!(solver.theory().local_atoms(old).is_empty());
    assert_eq!(
        solver.theory().certificate_atom_node_for_test(old).0,
        u32::MAX
    );
    let requests = requests.lock().unwrap();
    assert!(!requests.is_empty());
    assert!(requests
        .iter()
        .all(|(clause, _)| clause.iter().all(|literal| literal.var() != old)));
}

fn rejects_atom_retirement_state(field: u8) {
    use crate::engine::encode::retained_continuation::ReadinessFailure;
    use crate::engine::encode::retained_continuation::{Fault, RepeatFailure, FAULT};
    let (mut session, first, control) = prepared_script(BOOLEAN_SCOPE);
    let dag = Dag::build(&first, &control).unwrap();
    let owner = atom_lifetime_owner(&first, &control, &dag);
    let retired = match continue_checked(owner, fresh(&first, &control), &first, &control) {
        Ok(retired) => retired,
        Err(_) => panic!("first cached rejection owner must retire"),
    };
    let (second, _) = append_prepared(&mut session, BOOLEAN_POP);
    reset_observation();
    FAULT.with(|selected| *selected.borrow_mut() = Some(Fault::AtomRetirement(field)));
    let outcome = complete_scope_change(retired, &second, &control, &mut EngineStats::default());
    assert!(
        OBSERVATION.with(|state| state.borrow().fault_hit),
        "guard fixture must reach its injected state"
    );
    FAULT.with(|selected| *selected.borrow_mut() = None);
    assert!(
        matches!(
            outcome,
            Err(PopFailure::Search(RepeatFailure::Readiness(
                ReadinessFailure::Providers
            )))
        ),
        "guard {field} must refuse before search"
    );
    OBSERVATION.with(|state| {
        assert!(
            state.borrow().retired_atoms.is_empty(),
            "guard {field} must refuse before retirement"
        )
    });
}

#[test]
fn retire_atom_variables_refuses_the_batch_when_one_candidate_is_kept() {
    let (_session, first, control) = prepared_script(BOOLEAN_SCOPE);
    let dag = Dag::build(&first, &control).unwrap();
    let owner = atom_lifetime_owner(&first, &control, &dag);
    let mut retired = match continue_checked(owner, fresh(&first, &control), &first, &control) {
        Ok(owner) => owner,
        Err(_) => panic!("first check must succeed"),
    };
    let owner = retired.owner_mut();
    let variables: Vec<Var> = owner.solver.current_theory_variables().collect();
    assert!(!variables.is_empty(), "need a theory atom");
    let kept = variables[0];
    owner
        .solver
        .theory_mut()
        .inject_atom_retirement_state_for_test(kept, 21);
    let before: Vec<bool> = variables
        .iter()
        .map(|&variable| owner.solver.theory().can_retire_atom_variable(variable))
        .collect();
    assert!(
        !owner.solver.theory_mut().retire_atom_variables(&variables),
        "all-or-nothing: one kept candidate refuses the batch"
    );
    let after: Vec<bool> = variables
        .iter()
        .map(|&variable| owner.solver.theory().can_retire_atom_variable(variable))
        .collect();
    assert_eq!(
        before, after,
        "the identity table and euf_atoms are unchanged"
    );
}

#[test]
fn retire_theory_variables_refuses_the_batch_when_one_candidate_is_kept() {
    let (_session, first, control) = prepared_script(BOOLEAN_SCOPE);
    let dag = Dag::build(&first, &control).unwrap();
    let owner = atom_lifetime_owner(&first, &control, &dag);
    let mut retired = match continue_checked(owner, fresh(&first, &control), &first, &control) {
        Ok(owner) => owner,
        Err(_) => panic!("first check must succeed"),
    };
    let owner = retired.owner_mut();
    let variables: Vec<Var> = owner.solver.current_theory_variables().collect();
    assert!(!variables.is_empty(), "need a theory atom");
    let kept = variables[0];
    owner.solver.inject_atom_retirement_state_for_test(kept, 4);
    let before: Vec<bool> = variables
        .iter()
        .map(|&variable| owner.solver.can_retire_theory_variable(variable))
        .collect();
    assert!(
        !owner.solver.retire_theory_variables(&variables),
        "all-or-nothing: one kept candidate refuses the batch"
    );
    let after: Vec<bool> = variables
        .iter()
        .map(|&variable| owner.solver.can_retire_theory_variable(variable))
        .collect();
    assert_eq!(
        before, after,
        "is_theory and retired_variables are unchanged"
    );
}

#[test]
fn seeded_initial_keys_are_the_candidates_boolean_atom_keys() {
    use crate::engine::encode::retained_continuation::seed_initial_keys_for_test;
    let (_session, first, control) = prepared_script(BOOLEAN_SCOPE);
    let dag = Dag::build(&first, &control).unwrap();
    let owner = atom_lifetime_owner(&first, &control, &dag);
    let mut retired = match continue_checked(owner, fresh(&first, &control), &first, &control) {
        Ok(owner) => owner,
        Err(_) => panic!("first check must succeed"),
    };
    let owner = retired.owner_mut();
    let mut variables: Vec<Var> = owner.solver.current_theory_variables().collect();
    assert!(!variables.is_empty(), "need a theory atom");
    variables.sort_by_key(|&variable| variable.index());
    let by_variable_keys = |variables: &[Var]| -> FxHashSet<IrId> {
        let mut keys = FxHashSet::default();
        for &variable in variables {
            for kind in owner.solver.theory().atom_kinds_for_variable(variable) {
                if let AtomKind::Boolean(key) = kind {
                    keys.insert(key);
                }
            }
        }
        keys
    };
    let all = variables.iter().copied().collect::<FxHashSet<_>>();
    let keys = seed_initial_keys_for_test(owner.solver.theory(), &all, &control);
    let expected = by_variable_keys(&variables);
    assert!(!expected.is_empty(), "the fixture needs a Boolean atom");
    assert_eq!(keys, expected, "every candidate Boolean atom key is seeded");
    if variables.len() >= 2 {
        let half: Vec<Var> = variables
            .iter()
            .take(variables.len() / 2)
            .copied()
            .collect();
        let half_set = half.iter().copied().collect::<FxHashSet<_>>();
        let keys = seed_initial_keys_for_test(owner.solver.theory(), &half_set, &control);
        assert_eq!(
            keys,
            by_variable_keys(&half),
            "non-candidates contribute no keys"
        );
    }
}

#[test]
fn closure_invalidates_the_gate_chain_and_keeps_the_valid_gate() {
    use crate::engine::encode::retained_continuation::invalidation_closure_for_test;
    use crate::engine::retained::{GateKind, GateRecipe};
    let control = CheckControl::new(&Default::default());
    fn proxy_gate(output: Var, operand: Var) -> GateRecipe {
        GateRecipe {
            kind: GateKind::Proxy,
            output: output.pos(),
            operands: Box::new([operand.pos()]),
            directions: 0,
            // Clause-free: the chain below must flow through the operand
            // edge alone.
            clauses: [Box::new([]), Box::new([])],
            coverage: [None; 2],
        }
    }
    // v0 is retired; v1..v3 form a three-deep chain off it through gate
    // outputs; v6 is retired and produced by gate 4, whose operand is valid;
    // gate 3 consumes the valid variable v5; gate 5 names the chained v3 in a
    // clause literal while its own operand and output are valid, so only the
    // clause reference reaches it.
    let [v0, v1, v2, v3, v4, v5, v6, v7, v8] = [0u32, 1, 2, 3, 4, 5, 6, 7, 8].map(Var);
    let gates = vec![
        proxy_gate(v1, v0),
        proxy_gate(v2, v1),
        proxy_gate(v3, v2),
        proxy_gate(v4, v5),
        // Gate 4 names its (retired) output variable in no operand or clause,
        // so only the output mention reaches it.
        GateRecipe {
            kind: GateKind::Proxy,
            output: v6.pos(),
            operands: Box::new([v7.pos()]),
            directions: 0,
            clauses: [Box::new([]), Box::new([])],
            coverage: [None; 2],
        },
        GateRecipe {
            kind: GateKind::Proxy,
            output: v8.pos(),
            operands: Box::new([v5.pos()]),
            directions: 0,
            clauses: [Box::new([Box::new([v3.pos()])]), Box::new([])],
            coverage: [None; 2],
        },
    ];
    let retired = [v0, v6].into_iter().collect::<FxHashSet<_>>();
    let empty_keys = FxHashSet::<IrId>::default();
    let (variables, gate_set, keys) = invalidation_closure_for_test(
        &gates,
        &FxHashMap::default(),
        &FxHashMap::default(),
        &retired,
        &empty_keys,
        &control,
    );
    assert_eq!(
        variables,
        [v0, v6, v1, v2, v3, v8]
            .into_iter()
            .collect::<FxHashSet<_>>()
    );
    assert_eq!(
        gate_set,
        [0usize, 1, 2, 4, 5].into_iter().collect::<FxHashSet<_>>()
    );
    assert!(keys.is_empty(), "no projection or recipe contributes a key");
    assert!(
        !gate_set.contains(&3),
        "the gate consuming a valid variable stays valid"
    );
    for valid in [v4, v5, v7] {
        assert!(
            !variables.contains(&valid),
            "a valid variable is not invalidated"
        );
    }
}

#[test]
fn closure_invalidates_projections_and_recipes_through_gates_and_keys() {
    use crate::engine::encode::retained_continuation::invalidation_closure_for_test;
    use crate::engine::retained::{GateKind, GateRecipe, ProjectionRecipe, StoredProjection};
    let (_session, first, control) = prepared_script(
        "(set-logic QF_UF)(declare-const p0 Bool)(declare-const p1 Bool)(declare-const p2 Bool)\
         (declare-const p3 Bool)(declare-const p4 Bool)(declare-const p5 Bool)(declare-const p6 Bool)\
         (declare-const p7 Bool)(declare-const p8 Bool)(declare-const p9 Bool)(declare-const p10 Bool)\
         (declare-const p11 Bool)(declare-const p12 Bool)(declare-const p13 Bool)\
         (assert (or p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13))(check-sat)",
    );
    let dag = Dag::build(&first, &control).unwrap();
    let mut ids: Vec<IrId> = (0..dag.len() as u32).map(|id| dag.ir_id(id)).collect();
    ids.sort();
    ids.dedup();
    assert!(ids.len() >= 14, "the fixture needs fourteen distinct keys");
    let [lit_key, inside_key, start_key, before_key, after_key, no_lit_key, fixed_key, fixed_valid_key, parent_key, grandparent_key, projection_parent_key, valid_parent_key, initial_key, initial_parent_key] =
        <[IrId; 14]>::try_from(&ids[..14]).unwrap();
    fn proxy_gate(output: Var, operand: Var) -> GateRecipe {
        GateRecipe {
            kind: GateKind::Proxy,
            output: output.pos(),
            operands: Box::new([operand.pos()]),
            directions: 0,
            clauses: [Box::new([]), Box::new([])],
            coverage: [None; 2],
        }
    }
    // v0 is retired. Gates 0 and 2 read it or its consequence and are
    // invalid; gates 1 and 3 read only the valid v9.
    let [v0, v1, v2, v3, v4, v9] = [0u32, 1, 2, 3, 4, 9].map(Var);
    let gates = vec![
        proxy_gate(v1, v0),
        proxy_gate(v2, v9),
        proxy_gate(v3, v1),
        proxy_gate(v4, v9),
    ];
    let node = dag.node(0);
    let projection = |lit: Lit, gates: (usize, usize)| StoredProjection {
        operator: node.operator,
        sort: node.sort,
        lit,
        node: NO_NODE,
        proxy: NO_NODE,
        boolean_node: NO_NODE,
        fresh_ite: false,
        directions: 0,
        gates,
    };
    let projections = [
        // An invalid literal over valid gates only.
        (lit_key, projection(v1.pos(), (1, 2))),
        // A valid literal; the invalid gate 2 lies inside the range.
        (inside_key, projection(v9.pos(), (1, 3))),
        // The invalid gate 2 opens the range.
        (start_key, projection(v9.pos(), (2, 4))),
        // The range ends just before the invalid gate 2.
        (before_key, projection(v9.pos(), (1, 2))),
        // The range starts after every invalid gate.
        (after_key, projection(v9.pos(), (3, 4))),
        // No literal and an empty range.
        (no_lit_key, projection(NO_LIT, (3, 3))),
    ]
    .into_iter()
    .collect::<FxHashMap<_, _>>();
    let recipe = |fixed_gate: Option<usize>, prerequisites: &[IrId], recipe_side: &[IrId]| {
        ProjectionRecipe {
            fixed_gate,
            identity: projection(NO_LIT, (0, 0)),
            prerequisites: prerequisites.iter().map(|&key| (key, 0)).collect(),
            prerequisite_recipe: recipe_side.iter().map(|&key| (key, 0)).collect(),
            coverage: None,
            coverage_recipe: None,
            current_directions: 0,
        }
    };
    let recipes = [
        (fixed_key, recipe(Some(2), &[], &[])),
        (fixed_valid_key, recipe(Some(1), &[], &[])),
        (parent_key, recipe(None, &[fixed_key], &[])),
        // Reached only through the recipe-side prerequisite of a parent.
        (grandparent_key, recipe(None, &[], &[parent_key])),
        // Its prerequisite is invalid only through a projection.
        (projection_parent_key, recipe(None, &[inside_key], &[])),
        (
            valid_parent_key,
            recipe(None, &[before_key, fixed_valid_key], &[]),
        ),
        (initial_parent_key, recipe(None, &[initial_key], &[])),
    ]
    .into_iter()
    .collect::<FxHashMap<_, _>>();
    let retired = [v0].into_iter().collect::<FxHashSet<_>>();
    let initial = [initial_key].into_iter().collect::<FxHashSet<_>>();
    let (variables, gate_set, keys) =
        invalidation_closure_for_test(&gates, &projections, &recipes, &retired, &initial, &control);
    assert_eq!(
        variables,
        [v0, v1, v3].into_iter().collect::<FxHashSet<_>>()
    );
    assert_eq!(gate_set, [0usize, 2].into_iter().collect::<FxHashSet<_>>());
    assert_eq!(
        keys,
        [
            lit_key,
            inside_key,
            start_key,
            fixed_key,
            parent_key,
            grandparent_key,
            projection_parent_key,
            initial_key,
            initial_parent_key,
        ]
        .into_iter()
        .collect::<FxHashSet<_>>(),
        "exactly the keys that read an invalid variable, gate, or key"
    );
}

#[test]
fn checked_atom_retirement_rejects_physical_consumer() {
    rejects_atom_retirement_state(0);
}

#[test]
fn checked_atom_retirement_rejects_root_source() {
    rejects_atom_retirement_state(1);
}

#[test]
fn checked_atom_retirement_rejects_current_assertion_cache() {
    rejects_atom_retirement_state(2);
}

#[test]
fn checked_atom_retirement_rejects_current_projection_cache() {
    rejects_atom_retirement_state(3);
}

#[test]
fn checked_atom_retirement_rejects_assignment() {
    rejects_atom_retirement_state(4);
}

#[test]
fn checked_atom_retirement_rejects_trail() {
    rejects_atom_retirement_state(5);
}

#[test]
fn checked_atom_retirement_rejects_pending_delivery() {
    rejects_atom_retirement_state(6);
}

#[test]
fn checked_atom_retirement_rejects_delivery_buffer() {
    rejects_atom_retirement_state(7);
}

#[test]
fn checked_atom_retirement_rejects_decision_hint() {
    rejects_atom_retirement_state(8);
}

#[test]
fn checked_atom_retirement_rejects_euf_delivery() {
    rejects_atom_retirement_state(9);
}

#[test]
fn checked_atom_retirement_rejects_euf_pending_merge() {
    rejects_atom_retirement_state(10);
}

#[test]
fn checked_atom_retirement_rejects_euf_proof_edge() {
    rejects_atom_retirement_state(11);
}

#[test]
fn checked_atom_retirement_rejects_phase_hint() {
    rejects_atom_retirement_state(12);
}

#[test]
fn checked_atom_retirement_rejects_request_propagation() {
    rejects_atom_retirement_state(13);
}

#[test]
fn checked_atom_retirement_rejects_request_conflict() {
    rejects_atom_retirement_state(14);
}

#[test]
fn checked_atom_retirement_rejects_request_lemma() {
    rejects_atom_retirement_state(15);
}

#[test]
fn checked_atom_retirement_rejects_request_decision_hint() {
    rejects_atom_retirement_state(16);
}

#[test]
fn checked_atom_retirement_rejects_request_phase_hint() {
    rejects_atom_retirement_state(17);
}

#[test]
fn checked_atom_retirement_rejects_euf_delivery_position() {
    rejects_atom_retirement_state(18);
}

#[test]
fn checked_atom_retirement_rejects_euf_delivered_literal() {
    rejects_atom_retirement_state(19);
}

#[test]
fn checked_atom_retirement_rejects_missing_euf_node() {
    rejects_atom_retirement_state(20);
}

#[test]
fn checked_atom_retirement_rejects_missing_hub_meaning() {
    rejects_atom_retirement_state(21);
}

#[test]
fn checked_atom_retirement_rejects_missing_atom_link() {
    rejects_atom_retirement_state(22);
}

#[test]
fn checked_atom_retirement_rejects_missing_theory_role() {
    rejects_atom_retirement_state(23);
}

#[test]
fn checked_atom_retirement_rejects_retired_variable() {
    rejects_atom_retirement_state(24);
}

#[test]
fn checked_scope_change_reappearance_rebuilds_dependent_boolean_gates() {
    let script = "(set-logic QF_UF)(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-fun predicate (U) Bool)(declare-const p Bool)(assert p)(push 1)(assert (or p (and (predicate a) (predicate b))))(check-sat)";
    let (mut session, first, control) = prepared_script(script);
    let dag = Dag::build(&first, &control).unwrap();
    let owner = atom_lifetime_owner_in_scope(&first, &control, &dag, true);
    let old_key = (0..dag.len() as u32)
        .find(|&id| dag.node(id).operator == Operator::And)
        .map(|id| dag.ir_id(id))
        .unwrap();
    assert!(owner.projections.contains_key(&old_key));
    assert!(owner.recipes.contains_key(&old_key));
    let old: Vec<_> = owner
        .solver
        .theory()
        .producers_by_variable()
        .into_iter()
        .filter_map(|(variable, (kind, _))| {
            let AtomKind::Boolean(id) = kind else {
                return None;
            };
            let term = first.ir_term(id).unwrap();
            let p = first.assertions()[0].term;
            (term != p).then_some(variable)
        })
        .collect();
    assert_eq!(old.len(), 2);
    let old_variables = old.iter().copied().collect();
    let before_mentions = owner
        .solver
        .physical_variable_mentions_for_test(&old_variables, &control)
        .unwrap();
    assert!(before_mentions > 0);
    let retired = match continue_checked(owner, fresh(&first, &control), &first, &control) {
        Ok(retired) => retired,
        Err(ContinuationRefusal::Consumed(error)) => {
            panic!("first cached gate consumed: {error:?}")
        }
        Err(ContinuationRefusal::Reusable { reason, .. }) => {
            panic!("first cached gate reusable: {reason:?}")
        }
    };
    let (second, _) = append_prepared(&mut session, BOOLEAN_POP);
    reset_observation();
    let completed = atom_lifetime_result(complete_scope_change(
        retired,
        &second,
        &control,
        &mut EngineStats::default(),
    ));
    OBSERVATION.with(|state| {
        let state = state.borrow();
        assert!(state.invalidated_projections.contains(&old_key));
        assert!(old
            .iter()
            .all(|variable| state.retired_atoms.contains(variable)));
    });
    let current = completed.retired.owner();
    assert!(!current.projections.contains_key(&old_key));
    assert!(!current.recipes.contains_key(&old_key));
    assert!(!current.fixed.contains_key(&old_key));
    let after_mentions = current
        .solver
        .physical_variable_mentions_for_test(&old_variables, &control)
        .unwrap();
    assert_eq!(after_mentions, 0);
    eprintln!("scoped gate native physical mentions before={before_mentions} after={after_mentions}; projections and recipes removed");
    assert!(!current
        .solver
        .physical_mentions_variables(&old_variables, &control)
        .unwrap());
    assert!(!current
        .solver
        .retained_root_mentions_variables(&old_variables, &control)
        .unwrap());
    let (third, _) = append_prepared(
        &mut session,
        "(assert (not (and (predicate a) (predicate b))))(check-sat)",
    );
    let retired = match continue_checked(
        completed.retired.into_owner(),
        fresh(&third, &control),
        &third,
        &control,
    ) {
        Ok(retired) => retired,
        Err(_) => panic!("dependent gate owner must retire"),
    };
    let completed =
        complete_append(retired, &third, &control, &mut EngineStats::default()).unwrap();
    let EngineAnswer::Sat(candidate) = completed.answer else {
        panic!("rebuilt gates must be SAT");
    };
    retained_driver_model(&third, candidate);
    for variable in old {
        assert_eq!(
            completed.retired.owner().solver.model_value(variable.pos()),
            LBool::Undef
        );
        assert!(completed
            .retired
            .owner()
            .solver
            .theory()
            .local_atoms(variable)
            .is_empty());
    }
    assert!(matches!(
        solve(&third, &control, &mut EngineStats::default()),
        EngineAnswer::Sat(_)
    ));
}

#[test]
fn checked_pop_retires_absent_boolean_atom() {
    use crate::engine::encode::retained_continuation::complete_pop;
    let (mut session, first, control) = prepared_script(BOOLEAN_SCOPE);
    let dag = Dag::build(&first, &control).unwrap();
    let owner = atom_lifetime_owner(&first, &control, &dag);
    let old = scoped_atom_variable(&owner, &first);
    let retired = match continue_checked(owner, fresh(&first, &control), &first, &control) {
        Ok(retired) => retired,
        Err(_) => panic!("first pure pop owner must retire"),
    };
    let (second, _) = append_prepared(&mut session, "(pop 1)(check-sat)");
    let completed = atom_lifetime_result(complete_pop(
        retired,
        &second,
        &control,
        &mut EngineStats::default(),
    ));
    assert!(matches!(completed.answer, EngineAnswer::Sat(_)));
    assert_eq!(
        completed.retired.owner().solver.model_value(old.pos()),
        LBool::Undef
    );
    assert!(completed
        .retired
        .owner()
        .solver
        .theory()
        .local_atoms(old)
        .is_empty());
}

#[test]
fn checked_scope_change_reappearance_introduces_a_new_equality_atom() {
    let script = "(set-logic QF_UF)(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-fun f (U) U)(declare-const p Bool)(assert p)(push 1)(assert (= (f a) b))(check-sat)";
    let (mut session, first, control) = prepared_script(script);
    let dag = Dag::build(&first, &control).unwrap();
    let owner = atom_lifetime_owner(&first, &control, &dag);
    let old = scoped_atom_variable(&owner, &first);
    let retired = match continue_checked(owner, fresh(&first, &control), &first, &control) {
        Ok(retired) => retired,
        Err(_) => panic!("first equality owner must retire"),
    };
    let (second, _) = append_prepared(&mut session, BOOLEAN_POP);
    let completed = atom_lifetime_result(complete_scope_change(
        retired,
        &second,
        &control,
        &mut EngineStats::default(),
    ));
    let (third, _) = append_prepared(&mut session, "(assert (= (f a) b))(check-sat)");
    let retired = match continue_checked(
        completed.retired.into_owner(),
        fresh(&third, &control),
        &third,
        &control,
    ) {
        Ok(retired) => retired,
        Err(_) => panic!("equality reappearance owner must retire"),
    };
    let completed =
        complete_append(retired, &third, &control, &mut EngineStats::default()).unwrap();
    assert!(matches!(completed.answer, EngineAnswer::Sat(_)));
    let new = scoped_atom_variable(completed.retired.owner(), &third);
    assert_ne!(old, new);
    assert_eq!(
        completed.retired.owner().solver.model_value(old.pos()),
        LBool::Undef
    );
}

fn retired_atom_branch_selection(selection: u8) {
    use crate::engine::encode::retained_continuation::complete_pop;
    let (mut session, first, control) = prepared_script(BOOLEAN_SCOPE);
    let dag = Dag::build(&first, &control).unwrap();
    let owner = atom_lifetime_owner(&first, &control, &dag);
    let old = scoped_atom_variable(&owner, &first);
    let retired = match continue_checked(owner, fresh(&first, &control), &first, &control) {
        Ok(retired) => retired,
        Err(_) => panic!("branch owner must retire"),
    };
    let (second, _) = append_prepared(&mut session, "(pop 1)(check-sat)");
    let mut completed = atom_lifetime_result(complete_pop(
        retired,
        &second,
        &control,
        &mut EngineStats::default(),
    ));
    assert!(matches!(completed.answer, EngineAnswer::Sat(_)));
    let solver = &mut completed.retired.owner_mut().solver;
    assert!(solver.is_retired_variable(old));
    assert_ne!(
        solver.atom_retirement_branch_for_test(old, selection),
        Some(old)
    );
    assert_eq!(solver.model_value(old.pos()), LBool::Undef);
}
#[test]
fn checked_retired_atom_is_skipped_by_score_pop() {
    retired_atom_branch_selection(0);
}
#[test]
fn checked_retired_atom_is_skipped_by_score_peek() {
    retired_atom_branch_selection(1);
}
#[test]
fn checked_retired_atom_is_skipped_by_queue_scan() {
    retired_atom_branch_selection(2);
}
#[test]
fn checked_retired_atom_is_skipped_by_queue_peek() {
    retired_atom_branch_selection(3);
}
#[test]
fn checked_retired_atom_is_skipped_by_theory_decision_hint() {
    retired_atom_branch_selection(4);
}

#[test]
fn checked_scope_change_retires_equality_with_one_absent_side() {
    use crate::engine::encode::retained_continuation::{complete_pop, complete_repeat};
    for replacement in [false, true] {
        let script = "(set-logic QF_UF)(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-fun f (U) U)(declare-fun predicate (U) Bool)(declare-const p Bool)(assert p)(assert (predicate b))(push 1)(assert (= (f a) b))(check-sat)";
        let (mut session, first, control) = prepared_script(script);
        let dag = Dag::build(&first, &control).unwrap();
        let owner = atom_lifetime_owner(&first, &control, &dag);
        let old = scoped_atom_variable(&owner, &first);
        let (kind, literal) = owner.solver.theory().producer_for_variable(old).unwrap();
        assert!(!literal.is_negated());
        let AtomKind::Equality(left, right) = kind else {
            panic!("expected equality");
        };
        let retired = match continue_checked(owner, fresh(&first, &control), &first, &control) {
            Ok(retired) => retired,
            Err(_) => panic!("equality owner must retire"),
        };
        let suffix = if replacement {
            BOOLEAN_POP
        } else {
            "(pop 1)(check-sat)"
        };
        let (second, _) = append_prepared(&mut session, suffix);
        assert_ne!(
            second.ir_term(left).is_none(),
            second.ir_term(right).is_none()
        );
        reset_observation();
        let completed = atom_lifetime_result(if replacement {
            complete_scope_change(retired, &second, &control, &mut EngineStats::default())
        } else {
            complete_pop(retired, &second, &control, &mut EngineStats::default())
        });
        OBSERVATION.with(|state| assert!(state.borrow().retired_atoms.contains(&old)));
        assert!(completed.retired.owner().solver.is_retired_variable(old));
        assert!(completed
            .retired
            .owner()
            .solver
            .theory()
            .local_atoms(old)
            .is_empty());
        assert_eq!(
            completed.retired.owner().solver.model_value(old.pos()),
            LBool::Undef
        );
        let EngineAnswer::Sat(candidate) = completed.answer else {
            panic!("retained equality pop must answer SAT");
        };
        retained_driver_model(&second, candidate);
        let (later, _) = append_prepared(&mut session, "(check-sat)");
        let retired = match continue_checked(
            completed.retired.into_owner(),
            fresh(&later, &control),
            &later,
            &control,
        ) {
            Ok(retired) => retired,
            Err(_) => panic!("later equality owner must replay"),
        };
        let completed =
            complete_repeat(retired, &later, &control, &mut EngineStats::default()).unwrap();
        let EngineAnswer::Sat(candidate) = completed.answer else {
            panic!("next retained check must answer SAT");
        };
        retained_driver_model(&later, candidate);
        let EngineAnswer::Sat(candidate) = solve(&later, &control, &mut EngineStats::default())
        else {
            panic!("fresh check must answer SAT");
        };
        retained_driver_model(&later, candidate);
    }
}

#[test]
fn checked_atom_retirement_preserves_accepted_variable_with_absent_producer_alias() {
    use crate::engine::encode::retained_continuation::retire_atoms_for_test;
    let warm = "(set-logic QF_UF)(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-const c U)(push 1)(assert (= (ite true a b) c))(check-sat)";
    let (mut session, warm_snapshot, control) = prepared_script(warm);
    let warm_dag = Dag::build(&warm_snapshot, &control).unwrap();
    let warm_owner = atom_lifetime_owner(&warm_snapshot, &control, &warm_dag);
    drop(warm_owner);
    let (first, _) = append_prepared(
        &mut session,
        "(pop 1)(assert (= a c))(push 1)(assert (= (ite true a b) c))(check-sat)",
    );
    let dag = Dag::build(&first, &control).unwrap();
    let owner = atom_lifetime_owner(&first, &control, &dag);
    let old = scoped_atom_variable(&owner, &first);
    let (kind, literal) = owner.solver.theory().producer_for_variable(old).unwrap();
    let AtomKind::Equality(left, right) = kind else {
        panic!("expected equality producer");
    };
    assert!(!literal.is_negated());
    let (second, _) = append_prepared(&mut session, "(pop 1)(check-sat)");
    assert!(second.ir_term(left).is_none() || second.ir_term(right).is_none());
    let mut retired = match continue_checked(owner, fresh(&second, &control), &second, &control) {
        Ok(retired) => retired,
        Err(ContinuationRefusal::Consumed(error)) => panic!("current alias consumed: {error:?}"),
        Err(ContinuationRefusal::Reusable { reason, .. }) => {
            panic!("current alias reusable: {reason:?}")
        }
    };
    let sink = &retired.owner().solver.certificate;
    assert!(sink
        .current_map
        .as_ref()
        .unwrap()
        .accepted_variable(old, sink.replay_stream.as_ref().unwrap())
        .is_ok());
    reset_observation();
    retire_atoms_for_test(retired.owner_mut(), &second, &control).unwrap();
    assert!(!retired.owner().solver.is_retired_variable(old));
    assert!(retired
        .owner()
        .solver
        .theory()
        .producer_for_variable(old)
        .is_some());
    OBSERVATION.with(|state| assert!(state.borrow().retired_atoms.is_empty()));
}

fn unsat_checked_retained_owner<'a>(
    snapshot: &'a QuerySnapshot,
    control: &'a CheckControl,
    dag: &'a Dag,
) -> RetainedEngine<RetainedCheckingCertificate<'a>> {
    let mut encoder = checked_producer_with_retention::<RetainedTables>(snapshot, control, dag);
    encoder.encode(control).unwrap();
    encoder.try_symmetry_breaking().unwrap();
    encoder.assert_implied_equalities().unwrap();
    encoder.bind_certificate_nodes();
    let mut activation = encoder.solver.certificate.activation_prefix();
    activation.extend(encoder.assumption_lits());
    let issuer = encoder.solver.consuming_retained_transaction_for_test();
    encoder
        .solver
        .certificate
        .structural_capture
        .arm_search_terminal(issuer, activation.clone());
    assert!(matches!(
        encoder.solver.solve(&activation, &mut || false),
        SolveResult::Unsat
    ));
    let original = encoder.engine.0;
    let mut owner = RetainedEngine::from_solver(original.solver, original.true_lit);
    owner.funcs = original.funcs;
    owner.next_func = original.next_func;
    owner.bool_atoms = original.bool_atoms;
    owner.theory_atom = original.theory_atom;
    owner.equalities = original
        .equalities
        .into_iter()
        .map(|(key, value)| {
            (
                key,
                crate::engine::retained::EncodedEquality {
                    lit: value.lit,
                    terms: (dag.ir_id(value.terms.0), dag.ir_id(value.terms.1)),
                },
            )
        })
        .collect();
    owner
}

enum Carried<'a> {
    Deferred(crate::engine::encode::retained_continuation::DeferredEngine<'a>),
    Ready(crate::engine::encode::retained_continuation::RetiredEngine<'a, NoLrat>),
}

fn assert_answers_equal(
    snapshot: &QuerySnapshot,
    retained: EngineAnswer<TransientCertificateFailure>,
    fresh: EngineAnswer<TransientCertificateFailure>,
) {
    match (retained, fresh) {
        (EngineAnswer::Sat(candidate), EngineAnswer::Sat(_)) => {
            retained_driver_model(snapshot, candidate);
        }
        (EngineAnswer::Unsat(artifacts), EngineAnswer::Unsat(fresh)) => {
            artifacts.validate_for(snapshot).unwrap();
            fresh.validate_for(snapshot).unwrap();
        }
        _ => panic!("retained answer differs from fresh"),
    }
}

fn warm_check_after_retained_pop(first: &str, pop_tail: &str, append_tail: &str) {
    use crate::engine::encode::retained_continuation::defer_checked_unsat;
    let (mut session, first, control) = prepared_script(first);
    let dag = Dag::build(&first, &control).unwrap();
    let (first_answer, first_evidence) =
        solve_checked(&first, &control, &mut EngineStats::default());
    assert_eq!(
        first_evidence,
        matches!(first_answer, EngineAnswer::Unsat(_)).then(|| UnsatEvidenceLevel::Lemma)
    );
    let carried = if matches!(first_answer, EngineAnswer::Unsat(_)) {
        let owner = unsat_checked_retained_owner(&first, &control, &dag);
        Carried::Deferred(defer_checked_unsat(owner, &first, &control).unwrap())
    } else {
        let owner = atom_lifetime_owner(&first, &control, &dag);
        Carried::Ready(
            match continue_checked(owner, fresh(&first, &control), &first, &control) {
                Ok(retired) => retired,
                Err(ContinuationRefusal::Consumed(error)) => {
                    panic!("retained continuation consumed: {error:?}")
                }
                Err(ContinuationRefusal::Reusable { reason, .. }) => {
                    panic!("retained continuation reusable: {reason:?}")
                }
            },
        )
    };
    let (second, _) = append_prepared(&mut session, pop_tail);
    let second_fresh = solve_checked(&second, &control, &mut EngineStats::default());
    let completed = match carried {
        Carried::Deferred(deferred) => {
            deferred.complete_scope_change(&second, &control, &mut EngineStats::default())
        }
        Carried::Ready(retired) => {
            complete_scope_change(retired, &second, &control, &mut EngineStats::default())
        }
    };
    let completed = match completed {
        Ok(completed) => completed,
        Err(PopFailure::Search(error)) => panic!("retained scope change search: {error:?}"),
        Err(PopFailure::Continuation(ContinuationRefusal::Consumed(error))) => {
            panic!("retained scope change consumed: {error:?}")
        }
        Err(PopFailure::Continuation(ContinuationRefusal::Reusable { reason, .. })) => {
            panic!("retained scope change reusable: {reason:?}")
        }
    };
    assert_answers_equal(&second, completed.answer, second_fresh.0);
    assert!(completed
        .retired
        .owner()
        .solver
        .certificate
        .ready_for_search());
    let (third, _) = append_prepared(&mut session, append_tail);
    let third_fresh = solve_checked(&third, &control, &mut EngineStats::default());
    let retired = match continue_checked(
        completed.retired.into_owner(),
        fresh(&third, &control),
        &third,
        &control,
    ) {
        Ok(retired) => retired,
        Err(ContinuationRefusal::Consumed(error)) => {
            panic!("append continuation consumed: {error:?}")
        }
        Err(ContinuationRefusal::Reusable { reason, .. }) => {
            panic!("append continuation reusable: {reason:?}")
        }
    };
    let completed = match complete_append(retired, &third, &control, &mut EngineStats::default()) {
        Ok(completed) => completed,
        Err(error) => panic!("warm append refused: {error:?}"),
    };
    assert_answers_equal(&third, completed.answer, third_fresh.0);
    assert!(completed
        .retired
        .owner()
        .solver
        .certificate
        .ready_for_search());
}

#[test]
fn checked_warm_append_after_retained_pop_keeps_the_certificate_valid() {
    let header = "(set-logic QF_UF)(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-const c U)";
    warm_check_after_retained_pop(
        &format!("{header}(assert (= b c))(assert (= a a))(push 1)(assert (= a b))(check-sat)"),
        "(pop 1)(check-sat)",
        "(assert (not (= a b)))(check-sat)",
    );
}

#[test]
fn checked_warm_append_after_retained_pop_matches_fresh_on_minimized_scripts() {
    let header = "(set-logic QF_UF)(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-const c U)(declare-const p Bool)(declare-const q Bool)(declare-fun f (U) U)";
    let scripts = [
        "(assert (not (= (f a) (f b))))(push 1)(assert (= a b))(assert (not (= a a)))(push 1)(push 1)(pop 1)(pop 1)(check-sat)",
        "(assert (not (= (f a) (f b))))(push 1)(assert (not (= a b)))(push 1)(pop 1)(check-sat)",
        "(assert (= b c))(assert (= a a))(push 1)(assert (not (= a b)))(push 1)(pop 1)(check-sat)",
        "(assert (= b c))(assert (= a a))(push 1)(assert (= a b))(check-sat)",
    ];
    for first in scripts {
        warm_check_after_retained_pop(
            &format!("{header}{first}"),
            "(pop 1)(check-sat)",
            "(assert (not (= a b)))(check-sat)",
        );
    }
}

#[test]
fn checked_current_support_keeps_boolean_application_role() {
    let (mut session, first, control) = prepared_script(
        "(set-logic QF_UF)(declare-sort U 0)(declare-fun f (Bool) U)\
         (declare-fun g (Bool) U)(declare-fun predicate (U) Bool)\
         (declare-const a U)(declare-const x U)(push 1)\
         (assert (predicate a))(assert (= (f (predicate a)) x))(check-sat)",
    );
    let dag = Dag::build(&first, &control).unwrap();
    let owner = checked_append_owner(&first, &control, &dag);
    let retired = match continue_checked(owner, fresh(&first, &control), &first, &control) {
        Ok(retired) => retired,
        Err(_) => panic!("first owner must retire"),
    };
    let (second, _) = append_prepared(
        &mut session,
        "(pop 1)(push 1)(assert (= (f (predicate a)) x))\
         (assert (= (g (predicate a)) a))(check-sat)",
    );
    let completed = atom_lifetime_result(complete_scope_change(
        retired,
        &second,
        &control,
        &mut EngineStats::default(),
    ));
    let (fresh, _) = solve_checked(&second, &control, &mut EngineStats::default());
    assert_answers_equal(&second, completed.answer, fresh);
}

#[test]
fn checked_current_support_keeps_boolean_application_role_on_append() {
    let (mut session, first, control) = prepared_script(
        "(declare-sort U 0)(declare-fun TRUE () U)(declare-fun bool (Bool) U)\
         (declare-fun mem (U U) Bool)(declare-fun g_s19_20 () U)\
         (declare-fun g_s2_3 () U)(declare-fun g_s22_23 () U)\
         (declare-fun g_s23_24 () U)(declare-fun g_s26_27 () U)\
         (declare-fun g_s27_28 () U)(declare-fun g_s28$1_29 () U)\
         (declare-fun g_s29$1_30 () U)\
         (define-fun def_inv () Bool\
           (and (= g_s26_27 (bool (and (= g_s28$1_29 TRUE)\
                                     (mem g_s22_23 g_s29$1_30))))\
                (= g_s27_28 (bool (and (= g_s28$1_29 TRUE)\
                                     (mem g_s23_24 g_s29$1_30))))))\
         (assert def_inv)(check-sat)",
    );
    let dag = Dag::build(&first, &control).unwrap();
    let owner = checked_append_owner(&first, &control, &dag);
    let (second, _) = append_prepared(
        &mut session,
        "(define-fun lh_1 () Bool (mem g_s23_24 g_s2_3))\
         (define-fun lh_2 () Bool (mem g_s23_24 g_s19_20))\
         (assert (not (=> (and lh_1 lh_2)\
             (= (bool (and (= g_s28$1_29 TRUE)\
                           (= (bool (mem g_s23_24 g_s29$1_30)) TRUE)))\
                g_s27_28))))(check-sat)",
    );
    let retired = match continue_checked(owner, fresh(&second, &control), &second, &control) {
        Ok(retired) => retired,
        Err(_) => panic!("append owner must retire"),
    };
    let completed =
        complete_append(retired, &second, &control, &mut EngineStats::default()).unwrap();
    let (fresh, _) = solve_checked(&second, &control, &mut EngineStats::default());
    assert!(matches!(fresh, EngineAnswer::Sat(_)));
    assert_answers_equal(&second, completed.answer, fresh);
}

fn renewed_boolean_argument_support(distinct_results: bool) {
    let (mut session, first, control) = prepared_script(
        "(set-logic QF_UF)(declare-sort U 0)(declare-fun f (Bool) U)\
         (declare-const a U)(declare-const b U)(declare-const x U)(declare-const y U)\
         (push 1)(assert (= (f (not (= a b))) x))(check-sat)",
    );
    let dag = Dag::build(&first, &control).unwrap();
    let owner = checked_append_owner(&first, &control, &dag);
    let retired = match continue_checked(owner, fresh(&first, &control), &first, &control) {
        Ok(retired) => retired,
        Err(_) => panic!("first owner must retire"),
    };
    let (second, _) = append_prepared(&mut session, "(pop 1)(push 1)(assert true)(check-sat)");
    let completed = atom_lifetime_result(complete_scope_change(
        retired,
        &second,
        &control,
        &mut EngineStats::default(),
    ));
    let EngineAnswer::Sat(candidate) = completed.answer else {
        panic!("empty replacement scope must be satisfiable");
    };
    retained_driver_model(&second, candidate);
    let distinct = if distinct_results {
        "(assert (distinct x y))"
    } else {
        ""
    };
    let script = format!(
        "(pop 1)(push 1)(assert (= a b))(assert (= (f (not (= a b))) x))\
         (assert (= (f false) y)){distinct}(check-sat)"
    );
    let (third, _) = append_prepared(&mut session, &script);
    let renewed = atom_lifetime_result(complete_scope_change(
        completed.retired,
        &third,
        &control,
        &mut EngineStats::default(),
    ));
    if distinct_results {
        assert!(matches!(renewed.answer, EngineAnswer::Unsat(_)));
    } else {
        let EngineAnswer::Sat(candidate) = renewed.answer else {
            panic!("the replacement scope must be satisfiable");
        };
        retained_driver_model(&third, candidate);
    }
}

#[test]
fn checked_current_support_renews_boolean_argument_link_and_keeps_a_model() {
    renewed_boolean_argument_support(false);
}

#[test]
fn checked_current_support_renews_boolean_argument_link_and_decides_unsat() {
    renewed_boolean_argument_support(true);
}

#[test]
fn checked_current_support_renews_term_ite_definition_and_decides_unsat() {
    let (mut session, first, control) = prepared_script(
        "(set-logic QF_UF)(declare-sort U 0)(declare-const a U)(declare-const b U)\
         (declare-const x U)(declare-const p Bool)(push 1)\
         (assert (= (ite p a b) x))(check-sat)",
    );
    let dag = Dag::build(&first, &control).unwrap();
    let owner = checked_append_owner(&first, &control, &dag);
    let retired = match continue_checked(owner, fresh(&first, &control), &first, &control) {
        Ok(retired) => retired,
        Err(_) => panic!("first owner must retire"),
    };
    let (second, _) = append_prepared(&mut session, "(pop 1)(push 1)(assert true)(check-sat)");
    let completed = atom_lifetime_result(complete_scope_change(
        retired,
        &second,
        &control,
        &mut EngineStats::default(),
    ));
    let EngineAnswer::Sat(candidate) = completed.answer else {
        panic!("empty replacement scope must be satisfiable");
    };
    retained_driver_model(&second, candidate);
    let (third, _) = append_prepared(
        &mut session,
        "(pop 1)(push 1)(assert p)(assert (distinct (ite p a b) a))(check-sat)",
    );
    let renewed = atom_lifetime_result(complete_scope_change(
        completed.retired,
        &third,
        &control,
        &mut EngineStats::default(),
    ));
    assert!(matches!(renewed.answer, EngineAnswer::Unsat(_)));
    let (cold, _) = solve_checked(&third, &control, &mut EngineStats::default());
    assert!(matches!(cold, EngineAnswer::Unsat(_)));
}

#[test]
fn checked_current_support_retains_structurally_folded_term_ites() {
    for expression in ["(ite true a b)", "(ite false a b)", "(ite p a a)"] {
        let (mut session, first, control) = prepared_script(&format!(
            "(set-logic QF_UF)(declare-sort U 0)(declare-const a U)(declare-const b U)\
             (declare-const x U)(declare-const p Bool)(assert (= {expression} x))(check-sat)",
        ));
        let dag = Dag::build(&first, &control).unwrap();
        let owner = checked_append_owner(&first, &control, &dag);
        let (second, _) = append_prepared(&mut session, "(check-sat)");
        let retired = match continue_checked(owner, fresh(&second, &control), &second, &control) {
            Ok(retired) => retired,
            Err(_) => panic!("folded term must remain reusable"),
        };
        let completed =
            complete_append(retired, &second, &control, &mut EngineStats::default()).unwrap();
        let (cold, _) = solve_checked(&second, &control, &mut EngineStats::default());
        assert_answers_equal(&second, completed.answer, cold);
    }
}

#[test]
fn checked_current_support_refuses_a_shared_argument_of_new_applications() {
    use crate::engine::encode::retained_continuation::{RepeatFailure, SearchDeficit, OBSERVATION};
    let (mut session, first, control) = prepared_script(
        "(set-logic QF_UF)(declare-sort U 0)(declare-const a U)(declare-const b U)\
         (declare-const x U)(declare-const y U)(declare-const p Bool)\
         (declare-fun f (Bool) U)(declare-fun g (U Bool) U)\
         (push 1)(assert (= (f p) a))(check-sat)",
    );
    let dag = Dag::build(&first, &control).unwrap();
    let owner = checked_append_owner(&first, &control, &dag);
    let retired = match continue_checked(owner, fresh(&first, &control), &first, &control) {
        Ok(retired) => retired,
        Err(_) => panic!("first owner must retire"),
    };
    let (second, _) = append_prepared(&mut session, "(pop 1)(assert true)(check-sat)");
    let completed = atom_lifetime_result(complete_scope_change(
        retired,
        &second,
        &control,
        &mut EngineStats::default(),
    ));
    let (third, _) = append_prepared(
        &mut session,
        "(assert (= (g b (or p p)) x))(assert (= (g a p) y))(check-sat)",
    );
    let retired = match continue_checked(
        completed.retired.into_owner(),
        fresh(&third, &control),
        &third,
        &control,
    ) {
        Ok(retired) => retired,
        Err(_) => panic!("append must reach its support validation"),
    };
    OBSERVATION.with(|state| *state.borrow_mut() = Default::default());
    assert!(matches!(
        complete_append(retired, &third, &control, &mut EngineStats::default()),
        Err(RepeatFailure::MissingBinding(SearchDeficit::BooleanAtoms))
    ));
    OBSERVATION.with(|state| {
        let state = state.borrow();
        assert_eq!(state.phase, "delta");
        assert!(state.search_result.is_none());
    });
    let (cold, _) = solve_checked(&third, &control, &mut EngineStats::default());
    let EngineAnswer::Sat(candidate) = cold else {
        panic!("fresh answer must be SAT")
    };
    retained_driver_model(&third, candidate);
}

#[test]
fn checked_current_support_refuses_an_assumed_argument_of_a_new_application() {
    use crate::engine::encode::retained_continuation::{RepeatFailure, SearchDeficit, OBSERVATION};
    let (mut session, first, control) = prepared_script(
        "(set-logic QF_UF)(declare-sort U 0)(declare-const a U)(declare-const b U)\
         (declare-const c U)(declare-const x U)(declare-const y U)\
         (declare-fun f (Bool) U)(declare-fun g (U Bool) U)\
         (define-fun zz () Bool (= (f (= a b)) x))(check-sat-assuming (zz))",
    );
    let dag = Dag::build(&first, &control).unwrap();
    let owner = checked_append_owner(&first, &control, &dag);
    let (second, _) = append_prepared(&mut session, "(assert (= (g c (= a b)) y))(check-sat)");
    let retired = match continue_checked(owner, fresh(&second, &control), &second, &control) {
        Ok(retired) => retired,
        Err(_) => panic!("append must reach its support validation"),
    };
    OBSERVATION.with(|state| *state.borrow_mut() = Default::default());
    assert!(matches!(
        complete_append(retired, &second, &control, &mut EngineStats::default()),
        Err(RepeatFailure::MissingBinding(SearchDeficit::BooleanAtoms))
    ));
    OBSERVATION.with(|state| {
        let state = state.borrow();
        assert_eq!(state.phase, "delta");
        assert!(state.search_result.is_none());
    });
    let (cold, _) = solve_checked(&second, &control, &mut EngineStats::default());
    let EngineAnswer::Sat(candidate) = cold else {
        panic!("fresh answer must be SAT")
    };
    retained_driver_model(&second, candidate);
}

fn current_support_refusal_on_each_search_path(proxy: bool) {
    use crate::engine::encode::retained_continuation::{
        complete_repeat, search_append, search_repeat, RepeatFailure, SearchDeficit,
    };
    for path in 0..4 {
        let script = if proxy {
            "(set-logic QF_UF)(declare-const p Bool)(declare-fun f (Bool) Bool)(assert (f (not p)))(check-sat)"
        } else {
            "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(declare-const r Bool)(assert (or (and p q) r))(check-sat)"
        };
        let (mut session, first, control) = prepared_script(script);
        let dag = Dag::build(&first, &control).unwrap();
        let owner = checked_append_owner(&first, &control, &dag);
        let (second, _) = append_prepared(&mut session, "(check-sat)");
        let mut retired = match continue_checked(owner, fresh(&second, &control), &second, &control)
        {
            Ok(retired) => retired,
            Err(_) => panic!("support fixture must retire"),
        };
        let operator = if proxy { Operator::Not } else { Operator::And };
        let term = (0..dag.len() as u32)
            .find(|&id| dag.node(id).operator == operator)
            .map(|id| TermRef::Original(dag.node(id).term))
            .unwrap();
        let sink = &mut retired.owner_mut().solver.certificate;
        assert!(sink.current_literal(term).is_some());
        if proxy {
            sink.replay_approval.omit_proxy_support_for_test(term);
        } else {
            sink.replay_approval.omit_formula_support_for_test(term);
        }
        reset_observation();
        let mut stats = EngineStats::default();
        let error = match path {
            0 => search_repeat(retired, &second, &control, &mut stats).err(),
            1 => search_append(retired, &second, &control, &mut stats).err(),
            2 => complete_repeat(retired, &second, &control, &mut stats).err(),
            3 => complete_append(retired, &second, &control, &mut stats).err(),
            _ => unreachable!(),
        }
        .expect("unsupported encoding must refuse before search");
        let expected = if proxy {
            SearchDeficit::BooleanAtoms
        } else {
            SearchDeficit::QueryDirections
        };
        assert!(matches!(error, RepeatFailure::MissingBinding(actual) if actual == expected));
        OBSERVATION.with(|state| {
            let state = state.borrow();
            assert_eq!(state.phase, "delta");
            assert!(state.search_result.is_none());
        });
        assert_eq!(stats.search_time, Duration::ZERO);
        let (cold, _) = solve_checked(&second, &control, &mut EngineStats::default());
        let EngineAnswer::Sat(candidate) = cold else {
            panic!("cold control must be SAT");
        };
        retained_driver_model(&second, candidate);
    }
}

#[test]
fn checked_current_support_refuses_missing_formula_directions_on_each_search_path() {
    current_support_refusal_on_each_search_path(false);
}

#[test]
fn checked_current_support_refuses_missing_proxy_equivalence_on_each_search_path() {
    current_support_refusal_on_each_search_path(true);
}

#[test]
fn checked_current_support_refuses_a_boolean_application_with_a_changed_role() {
    use crate::engine::encode::retained_continuation::{RepeatFailure, SearchDeficit};
    let (mut session, first, control) = prepared_script(
        "(set-logic QF_UF)(declare-sort U 0)(declare-const a U)(declare-fun p (U) Bool)(assert (p a))(check-sat)",
    );
    let dag = Dag::build(&first, &control).unwrap();
    let owner = checked_append_owner(&first, &control, &dag);
    let (second, _) = append_prepared(&mut session, "(check-sat)");
    let mut retired = match continue_checked(owner, fresh(&second, &control), &second, &control) {
        Ok(retired) => retired,
        Err(_) => panic!("role fixture must retire"),
    };
    let id = (0..dag.len() as u32)
        .find(|&id| dag.boolean(id) && !dag.args(id).is_empty())
        .unwrap();
    let term = dag.ir_id(id);
    let hub = retired.owner_mut().solver.theory_mut();
    let node = hub.term_node(term).unwrap();
    hub.omit_term_for_test(term);
    hub.bind_existing_term(term, dag.node(id).sort, ENodeRole::Shared, node)
        .unwrap();
    reset_observation();
    let mut stats = EngineStats::default();
    assert!(matches!(
        complete_append(retired, &second, &control, &mut stats),
        Err(RepeatFailure::MissingBinding(SearchDeficit::Providers))
    ));
    OBSERVATION.with(|state| assert!(state.borrow().search_result.is_none()));
    assert_eq!(stats.search_time, Duration::ZERO);
}

fn current_argument_binding_refusal(damage: u8) {
    use crate::engine::encode::retained_continuation::{RepeatFailure, SearchDeficit};
    let script = if damage == 3 {
        "(set-logic QF_UF)(declare-fun f (Bool) Bool)(assert (f false))(check-sat)"
    } else if damage == 2 {
        "(set-logic QF_UF)(declare-fun f (Bool) Bool)(assert (f true))(check-sat)"
    } else {
        "(set-logic QF_UF)(declare-const p Bool)(declare-fun f (Bool) Bool)(assert (f (not p)))(check-sat)"
    };
    let (mut session, first, control) = prepared_script(script);
    let dag = Dag::build(&first, &control).unwrap();
    let owner = checked_append_owner(&first, &control, &dag);
    let (second, _) = append_prepared(&mut session, "(check-sat)");
    let mut retired = match continue_checked(owner, fresh(&second, &control), &second, &control) {
        Ok(retired) => retired,
        Err(_) => panic!("binding fixture must retire"),
    };
    let operator = match damage {
        2 => Operator::BoolConst(true),
        3 => Operator::BoolConst(false),
        _ => Operator::Not,
    };
    let id = (0..dag.len() as u32)
        .find(|&id| dag.node(id).operator == operator)
        .unwrap();
    let term = dag.ir_id(id);
    if damage == 0 {
        use crate::engine::encode::retained_continuation::{Fault, FAULT};
        FAULT.with(|fault| *fault.borrow_mut() = Some(Fault::ArgumentAcceptance));
    } else {
        let hub = retired.owner_mut().solver.theory_mut();
        let wrong = if damage == 2 {
            hub.false_node()
        } else {
            hub.true_node()
        };
        hub.omit_term_for_test(term);
        hub.bind_existing_term(term, dag.node(id).sort, ENodeRole::Shared, wrong)
            .unwrap();
    }
    reset_observation();
    let mut stats = EngineStats::default();
    let error = complete_append(retired, &second, &control, &mut stats).err();
    crate::engine::encode::retained_continuation::FAULT.with(|fault| *fault.borrow_mut() = None);
    assert!(
        matches!(
            error,
            Some(RepeatFailure::MissingBinding(SearchDeficit::BooleanAtoms))
        ),
        "binding damage {damage}: {error:?}"
    );
    OBSERVATION.with(|state| assert!(state.borrow().search_result.is_none()));
    assert_eq!(stats.search_time, Duration::ZERO);
}

#[test]
fn checked_current_support_refuses_an_unaccepted_argument_variable() {
    current_argument_binding_refusal(0);
}

#[test]
fn checked_current_support_refuses_an_argument_at_a_different_node() {
    current_argument_binding_refusal(1);
}

#[test]
fn checked_current_support_refuses_a_constant_at_the_wrong_node() {
    current_argument_binding_refusal(2);
    current_argument_binding_refusal(3);
}

#[test]
fn checked_current_support_requires_formula_directions_and_argument_bindings() {
    current_support_refusal_on_each_search_path(false);
    current_support_refusal_on_each_search_path(true);
    for damage in 0..4 {
        current_argument_binding_refusal(damage);
    }
}

#[test]
fn checked_current_support_refuses_folded_ites_at_the_wrong_branch_node() {
    use crate::engine::encode::retained_continuation::{RepeatFailure, SearchDeficit};
    for condition in ["true", "false"] {
        let script = format!(
            "(set-logic QF_UF)(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-const x U)(assert (= (ite {condition} a b) x))(check-sat)"
        );
        let (mut session, first, control) = prepared_script(&script);
        let dag = Dag::build(&first, &control).unwrap();
        let owner = checked_append_owner(&first, &control, &dag);
        let (second, _) = append_prepared(&mut session, "(check-sat)");
        let mut retired = match continue_checked(owner, fresh(&second, &control), &second, &control)
        {
            Ok(retired) => retired,
            Err(_) => panic!("folded ite fixture must retire"),
        };
        let id = (0..dag.len() as u32)
            .find(|&id| dag.node(id).operator == Operator::Ite)
            .unwrap();
        let args = dag.args(id);
        let wrong_branch = args[if condition == "true" { 2 } else { 1 }];
        let hub = retired.owner_mut().solver.theory_mut();
        let wrong = hub.term_node(dag.ir_id(wrong_branch)).unwrap();
        hub.omit_term_for_test(dag.ir_id(id));
        hub.bind_existing_term(dag.ir_id(id), dag.node(id).sort, ENodeRole::Shared, wrong)
            .unwrap();
        reset_observation();
        let mut stats = EngineStats::default();
        assert!(matches!(
            complete_append(retired, &second, &control, &mut stats),
            Err(RepeatFailure::MissingBinding(SearchDeficit::Providers))
        ));
        OBSERVATION.with(|state| assert!(state.borrow().search_result.is_none()));
        assert_eq!(stats.search_time, Duration::ZERO);
    }
}

#[test]
fn checked_current_support_retains_formula_directions_on_each_search_path() {
    use crate::engine::encode::retained_continuation::{
        complete_repeat, search_append, search_repeat, UnsealedAnswer,
    };
    for path in 0..4 {
        let (mut session, first, control) = prepared_script(
            "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(declare-const r Bool)(assert (or (and p q) r))(check-sat)",
        );
        let dag = Dag::build(&first, &control).unwrap();
        let owner = checked_append_owner(&first, &control, &dag);
        let (second, _) = append_prepared(&mut session, "(check-sat)");
        let retired = match continue_checked(owner, fresh(&second, &control), &second, &control) {
            Ok(retired) => retired,
            Err(_) => panic!("direction fixture must retire"),
        };
        let mut stats = EngineStats::default();
        match path {
            0 | 1 => {
                let answer = if path == 0 {
                    search_repeat(retired, &second, &control, &mut stats)
                } else {
                    search_append(retired, &second, &control, &mut stats)
                }
                .expect("covered formula directions must remain retained");
                let UnsealedAnswer::Sat(candidate) = answer.answer else {
                    panic!("repeat must be SAT");
                };
                retained_driver_model(&second, *candidate);
            }
            2 | 3 => {
                let answer = if path == 2 {
                    complete_repeat(retired, &second, &control, &mut stats)
                } else {
                    complete_append(retired, &second, &control, &mut stats)
                }
                .expect("covered formula directions must complete");
                let EngineAnswer::Sat(candidate) = answer.answer else {
                    panic!("repeat must be SAT");
                };
                retained_driver_model(&second, candidate);
            }
            _ => unreachable!(),
        }
    }
}

#[test]
fn checked_current_support_preserves_the_proxy_when_a_changed_binding_is_rejected() {
    let (mut session, first, control) = prepared_script(
        "(set-logic QF_UF)(declare-const p Bool)(declare-fun f (Bool) Bool)(declare-fun g (Bool) Bool)(assert (f (not p)))(check-sat)",
    );
    let dag = Dag::build(&first, &control).unwrap();
    let owner = checked_append_owner(&first, &control, &dag);
    let (second, _) = append_prepared(&mut session, "(assert (g (not p)))(check-sat)");
    let mut retired = match continue_checked(owner, fresh(&second, &control), &second, &control) {
        Ok(retired) => retired,
        Err(_) => panic!("source literal fixture must retire"),
    };
    let id = (0..dag.len() as u32)
        .find(|&id| dag.node(id).operator == Operator::Not)
        .unwrap();
    retired
        .owner_mut()
        .solver
        .certificate
        .replay_approval
        .use_proxy_source_for_test(TermRef::Original(dag.node(id).term));
    use crate::engine::encode::retained_continuation::RepeatFailure;
    reset_observation();
    let mut stats = EngineStats::default();
    let error = complete_append(retired, &second, &control, &mut stats)
        .err()
        .unwrap();
    assert!(
        matches!(error, RepeatFailure::Execution(RetainedTransportError::Certificate(actual))
        if actual == TransientCertificateFailure::rejected(crate::certify::CertificateError::InvalidDefinition))
    );
    OBSERVATION.with(|state| assert!(state.borrow().search_result.is_none()));
    assert_eq!(stats.search_time, Duration::ZERO);
}

#[test]
fn checked_current_support_retains_boolean_arguments_on_each_search_path() {
    use crate::engine::encode::retained_continuation::{
        complete_repeat, search_append, search_repeat, UnsealedAnswer,
    };
    for argument in ["(not p)", "true", "false"] {
        for path in 0..4 {
            let (mut session, first, control) = prepared_script(&format!(
            "(set-logic QF_UF)(declare-const p Bool)(declare-fun f (Bool) Bool)(assert (f {argument}))(check-sat)"
        ));
            let dag = Dag::build(&first, &control).unwrap();
            let owner = checked_append_owner(&first, &control, &dag);
            let (second, _) = append_prepared(&mut session, "(check-sat)");
            let retired = match continue_checked(owner, fresh(&second, &control), &second, &control)
            {
                Ok(retired) => retired,
                Err(_) => panic!("argument fixture must retire"),
            };
            let mut stats = EngineStats::default();
            match path {
                0 | 1 => {
                    let answer = if path == 0 {
                        search_repeat(retired, &second, &control, &mut stats)
                    } else {
                        search_append(retired, &second, &control, &mut stats)
                    }
                    .expect("covered Boolean argument must remain retained");
                    let UnsealedAnswer::Sat(candidate) = answer.answer else {
                        panic!("repeat must be SAT");
                    };
                    retained_driver_model(&second, *candidate);
                }
                2 | 3 => {
                    let answer = if path == 2 {
                        complete_repeat(retired, &second, &control, &mut stats)
                    } else {
                        complete_append(retired, &second, &control, &mut stats)
                    }
                    .expect("covered Boolean argument must complete");
                    let EngineAnswer::Sat(candidate) = answer.answer else {
                        panic!("repeat must be SAT");
                    };
                    retained_driver_model(&second, candidate);
                }
                _ => unreachable!(),
            }
        }
    }
}

#[test]
fn checked_current_support_admits_a_pending_direction_on_repeat() {
    use crate::engine::encode::retained_continuation::{
        complete_repeat, search_repeat, Fault, RepeatFailure, FAULT,
    };
    for complete in [false, true] {
        let (mut session, first, control) = prepared_script(
            "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(declare-const r Bool)\
             (assert (or (and p q) r))(check-sat)",
        );
        let dag = Dag::build(&first, &control).unwrap();
        let owner = checked_append_owner(&first, &control, &dag);
        let (second, _) = append_prepared(&mut session, "(check-sat)");
        let mut retired = match continue_checked(owner, fresh(&second, &control), &second, &control)
        {
            Ok(retired) => retired,
            Err(_) => panic!("direction fixture must retire"),
        };
        let id = (0..dag.len() as u32)
            .find(|&id| dag.node(id).operator == Operator::And)
            .unwrap();
        let sink = &mut retired.owner_mut().solver.certificate;
        let artifact = sink.structural_capture.local_context().unwrap();
        sink.replay_approval
            .defer_formula_clause_for_test(TermRef::Original(dag.node(id).term), artifact);
        reset_observation();
        FAULT.with(|fault| *fault.borrow_mut() = Some(Fault::AppendDeltaAdmission));
        let mut stats = EngineStats::default();
        let error = if complete {
            complete_repeat(retired, &second, &control, &mut stats).err()
        } else {
            search_repeat(retired, &second, &control, &mut stats).err()
        };
        FAULT.with(|fault| *fault.borrow_mut() = None);
        assert!(matches!(error, Some(RepeatFailure::Execution(actual))
            if actual == RetainedTransportError::Certificate(TransientCertificateFailure::MISSING_PAYLOAD)));
        OBSERVATION.with(|state| {
            let state = state.borrow();
            assert!(state.fault_hit);
            assert_eq!(state.phase, "delta");
            assert!(state.search_result.is_none());
        });
        assert_eq!(stats.search_time, Duration::ZERO);
    }
}

#[test]
fn checked_current_support_does_not_require_unused_flattened_or_constant_directions() {
    use crate::engine::encode::retained_continuation::complete_repeat;
    for constant in [false, true] {
        let script = if constant {
            "(set-logic QF_UF)(declare-fun f (Bool) Bool)(assert (f true))(check-sat)"
        } else {
            "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)\
             (assert (or (or p p) q))(check-sat)"
        };
        let (mut session, first, control) = prepared_script(script);
        let dag = Dag::build(&first, &control).unwrap();
        let owner = checked_append_owner(&first, &control, &dag);
        let (second, _) = append_prepared(&mut session, "(check-sat)");
        let mut retired = match continue_checked(owner, fresh(&second, &control), &second, &control)
        {
            Ok(retired) => retired,
            Err(_) => panic!("unused direction fixture must retire"),
        };
        let id = (0..dag.len() as u32)
            .find(|&id| {
                if constant {
                    dag.node(id).operator == Operator::BoolConst(true)
                } else {
                    dag.flattened(id) && dag.node(id).operator == Operator::Or
                }
            })
            .unwrap();
        let term = TermRef::Original(dag.node(id).term);
        let literal = if constant {
            retired.owner().true_lit
        } else {
            let child = dag.args(id)[0];
            let (atom, _) = AtomProjection::new(&second).boolean_atom(dag.ir_id(child));
            retired.owner().solver.theory().atom_lit(atom).unwrap()
        };
        let sink = &mut retired.owner_mut().solver.certificate;
        sink.replay_approval
            .set_current_literal_for_test(term, literal);
        assert_eq!(sink.current_literal(term), Some(literal));
        sink.replay_approval.omit_formula_support_for_test(term);
        let answer = complete_repeat(retired, &second, &control, &mut EngineStats::default())
            .expect("unused directions must not block retained search");
        let EngineAnswer::Sat(candidate) = answer.answer else {
            panic!("control must be SAT");
        };
        retained_driver_model(&second, candidate);
    }
}
