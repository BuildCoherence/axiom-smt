fn retained_graph_rejection(
    reason: super::super::retained::ReplayIncompatibility,
) -> Result<(), super::super::retained::RetainedPreparationError> {
    Err(super::super::retained::RetainedPreparationError::Rejected(
        super::super::retained::ReuseRejection::CheckedReplay(reason),
    ))
}

fn retained_graph_producer(snapshot: &QuerySnapshot, control: &CheckControl) -> RetainedEngine {
    let mut owner = RetainedEngine::new(DisabledCertificateSink);
    retained_prepare(&mut owner, snapshot, control);
    let dag = Dag::build(snapshot, control).unwrap();
    let mut view =
        Encoder::<DisabledCertificateSink, &mut RetainedEngine>::view(snapshot, &dag, &mut owner)
            .ok()
            .unwrap();
    view.encode_delta(control).unwrap();
    drop(view);
    owner
}

fn retained_graph_checked_owner<'a>(
    snapshot: &'a QuerySnapshot,
    producer: RetainedEngine,
) -> RetainedEngine<CheckingCertificate<'a>> {
    retained_graph_owner_with_certificate(CheckingCertificate::new(snapshot), producer)
}

fn retained_graph_owner_with_certificate<C: super::super::sat::certificate::ConsumptionSink>(
    certificate: C,
    mut producer: RetainedEngine,
) -> RetainedEngine<C> {
    let theory = std::mem::replace(producer.solver.theory_mut(), TheoryHub::new_uf_only());
    let mut solver = Solver::new_with_certificate(theory, certificate);
    for index in 0..producer.solver.num_vars() {
        let variable = solver.new_var();
        assert_eq!(variable, Var(index));
        if producer.solver.is_frozen(variable) {
            solver.freeze_var(variable);
        }
    }
    let mut owner = RetainedEngine::from_solver(solver, producer.true_lit);
    owner.funcs = std::mem::take(&mut producer.funcs);
    owner.next_func = producer.next_func;
    owner.equalities = std::mem::take(&mut producer.equalities);
    owner.bool_atoms = std::mem::take(&mut producer.bool_atoms);
    owner.theory_atom = std::mem::take(&mut producer.theory_atom);
    *owner = std::mem::take(&mut *producer);
    owner
}

fn retained_graph_key(owner: &RetainedEngine, operator: Operator) -> IrId {
    *owner
        .projections
        .iter()
        .find(|(_, stored)| stored.operator == operator)
        .unwrap()
        .0
}

const RETAINED_GRAPH_SCRIPT: &str = "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(declare-const r Bool)(declare-fun g (Bool) Bool)(assert (g (and p (or q r))))(check-sat)";

#[test]
fn retained_checked_graph_rejects_unfrozen_occurrence_literal() {
    let (_session, snapshot, control) = prepared_script(RETAINED_GRAPH_SCRIPT);
    let mut producer = retained_graph_producer(&snapshot, &control);
    let invalid = producer.solver.new_var().pos();
    let occurrence = producer.occurrences.values_mut().next().unwrap();
    occurrence.clauses = vec![vec![invalid].into_boxed_slice()].into_boxed_slice();
    occurrence.recipe = occurrence.clauses.clone();
    let owner = retained_graph_checked_owner(&snapshot, producer);
    assert_eq!(
        validate_retained_projections(&snapshot, &control, &owner),
        retained_graph_rejection(super::super::retained::ReplayIncompatibility::InvalidRecipe)
    );
}

#[test]
fn retained_checked_graph_rejects_two_node_cycle() {
    let (_session, snapshot, control) = prepared_script(RETAINED_GRAPH_SCRIPT);
    let mut producer = retained_graph_producer(&snapshot, &control);
    let and = retained_graph_key(&producer, Operator::And);
    let or = retained_graph_key(&producer, Operator::Or);
    for (key, child) in [(and, or), (or, and)] {
        let recipe = producer.recipes.get_mut(&key).unwrap();
        recipe.prerequisites = Box::new([(child, POS)]);
        recipe.prerequisite_recipe = recipe.prerequisites.clone();
    }
    let owner = retained_graph_checked_owner(&snapshot, producer);
    assert_eq!(
        validate_retained_projections(&snapshot, &control, &owner),
        retained_graph_rejection(super::super::retained::ReplayIncompatibility::CyclicRecipe)
    );
}

#[test]
fn retained_checked_graph_rejects_missing_root_projection_recipe() {
    let (_session, snapshot, control) = prepared_script(RETAINED_GRAPH_SCRIPT);
    let mut producer = retained_graph_producer(&snapshot, &control);
    let root = *producer
        .projections
        .iter()
        .find(|(key, stored)| {
            matches!(stored.operator, Operator::Apply(_))
                && !producer.recipes[key].prerequisites.is_empty()
        })
        .unwrap()
        .0;
    producer.recipes.remove(&root);
    let owner = retained_graph_checked_owner(&snapshot, producer);
    assert_eq!(
        validate_retained_projections(&snapshot, &control, &owner),
        retained_graph_rejection(super::super::retained::ReplayIncompatibility::MissingRecipe)
    );
}

#[test]
fn retained_checked_graph_rejects_foreign_recipe_key() {
    let (_session, snapshot, control) = prepared_script(RETAINED_GRAPH_SCRIPT);
    let (_foreign_session, foreign, foreign_control) = prepared_script(RETAINED_GRAPH_SCRIPT);
    let foreign_producer = retained_graph_producer(&foreign, &foreign_control);
    let root = |owner: &RetainedEngine| {
        *owner
            .projections
            .iter()
            .find(|(key, stored)| {
                matches!(stored.operator, Operator::Apply(_))
                    && !owner.recipes[key].prerequisites.is_empty()
            })
            .unwrap()
            .0
    };
    let foreign_key = root(&foreign_producer);
    let mut producer = retained_graph_producer(&snapshot, &control);
    let key = root(&producer);
    let recipe = producer.recipes.remove(&key).unwrap();
    let projection = producer.projections.remove(&key).unwrap();
    producer.recipes.insert(foreign_key, recipe);
    producer.projections.insert(foreign_key, projection);
    let owner = retained_graph_checked_owner(&snapshot, producer);
    assert_eq!(
        validate_retained_projections(&snapshot, &control, &owner),
        retained_graph_rejection(super::super::retained::ReplayIncompatibility::AlienRecipe)
    );
}

#[test]
fn retained_checked_graph_rejects_orphan_recipe() {
    let (_session, snapshot, control) = prepared_script(RETAINED_GRAPH_SCRIPT);
    let mut producer = retained_graph_producer(&snapshot, &control);
    let key = retained_graph_key(&producer, Operator::Or);
    producer.projections.remove(&key);
    let owner = retained_graph_checked_owner(&snapshot, producer);
    assert_eq!(
        validate_retained_projections(&snapshot, &control, &owner),
        retained_graph_rejection(super::super::retained::ReplayIncompatibility::InvalidRecipe)
    );
}

#[test]
fn retained_checked_graph_rejects_missing_off_dag_parent() {
    let (mut session, snapshot, control) = prepared_script(RETAINED_GRAPH_SCRIPT);
    let mut producer = retained_graph_producer(&snapshot, &control);
    let child = retained_graph_key(&producer, Operator::Or);
    producer.projections.remove(&child);
    producer.recipes.remove(&child);
    let (next, control) =
        append_prepared(&mut session, "(reset-assertions)(assert true)(check-sat)");
    let owner = retained_graph_checked_owner(&next, producer);
    assert_eq!(
        validate_retained_projections(&next, &control, &owner),
        retained_graph_rejection(super::super::retained::ReplayIncompatibility::MissingRecipe)
    );
}

#[test]
fn retained_checked_graph_rejects_changed_prerequisite_recipe() {
    let (_session, snapshot, control) = prepared_script(RETAINED_GRAPH_SCRIPT);
    let mut producer = retained_graph_producer(&snapshot, &control);
    let key = retained_graph_key(&producer, Operator::And);
    producer.recipes.get_mut(&key).unwrap().prerequisites = Box::new([]);
    let owner = retained_graph_checked_owner(&snapshot, producer);
    assert_eq!(
        validate_retained_projections(&snapshot, &control, &owner),
        retained_graph_rejection(super::super::retained::ReplayIncompatibility::InvalidRecipe)
    );
}

#[test]
fn retained_checked_graph_rejects_invalid_prerequisite_direction() {
    let (_session, snapshot, control) = prepared_script(RETAINED_GRAPH_SCRIPT);
    let mut producer = retained_graph_producer(&snapshot, &control);
    let key = retained_graph_key(&producer, Operator::And);
    let recipe = producer.recipes.get_mut(&key).unwrap();
    recipe.prerequisites[0].1 = 0;
    recipe.prerequisite_recipe = recipe.prerequisites.clone();
    let owner = retained_graph_checked_owner(&snapshot, producer);
    assert_eq!(
        validate_retained_projections(&snapshot, &control, &owner),
        retained_graph_rejection(super::super::retained::ReplayIncompatibility::InvalidRecipe)
    );
}

#[test]
fn retained_checked_graph_rejects_self_cycle() {
    let (_session, snapshot, control) = prepared_script(RETAINED_GRAPH_SCRIPT);
    let mut producer = retained_graph_producer(&snapshot, &control);
    let key = retained_graph_key(&producer, Operator::And);
    let recipe = producer.recipes.get_mut(&key).unwrap();
    recipe.prerequisites[0].0 = key;
    recipe.prerequisite_recipe = recipe.prerequisites.clone();
    let owner = retained_graph_checked_owner(&snapshot, producer);
    assert_eq!(
        validate_retained_projections(&snapshot, &control, &owner),
        retained_graph_rejection(super::super::retained::ReplayIncompatibility::CyclicRecipe)
    );
}

#[test]
fn retained_checked_graph_rejects_foreign_prerequisite() {
    let (_session, snapshot, control) = prepared_script(RETAINED_GRAPH_SCRIPT);
    let (_foreign_session, foreign, foreign_control) = prepared_script(RETAINED_GRAPH_SCRIPT);
    let foreign_dag = Dag::build(&foreign, &foreign_control).unwrap();
    let mut producer = retained_graph_producer(&snapshot, &control);
    let key = retained_graph_key(&producer, Operator::And);
    let recipe = producer.recipes.get_mut(&key).unwrap();
    recipe.prerequisites[0].0 = foreign_dag.ir_id(0);
    recipe.prerequisite_recipe = recipe.prerequisites.clone();
    let owner = retained_graph_checked_owner(&snapshot, producer);
    assert_eq!(
        validate_retained_projections(&snapshot, &control, &owner),
        retained_graph_rejection(super::super::retained::ReplayIncompatibility::AlienRecipe)
    );
}

#[test]
fn retained_checked_graph_rejects_changed_occurrence_recipe() {
    let (_session, snapshot, control) = prepared_script(RETAINED_GRAPH_SCRIPT);
    let mut producer = retained_graph_producer(&snapshot, &control);
    let occurrence = producer.occurrences.values_mut().next().unwrap();
    occurrence.recipe = Box::new([]);
    assert!(!occurrence.clauses.is_empty());
    let owner = retained_graph_checked_owner(&snapshot, producer);
    assert_eq!(
        validate_retained_projections(&snapshot, &control, &owner),
        retained_graph_rejection(super::super::retained::ReplayIncompatibility::InvalidRecipe)
    );
}

#[test]
fn retained_checked_graph_rejects_invalid_occurrence_literal() {
    let (_session, snapshot, control) = prepared_script(RETAINED_GRAPH_SCRIPT);
    let mut producer = retained_graph_producer(&snapshot, &control);
    let invalid = Var(producer.solver.num_vars()).pos();
    let occurrence = producer.occurrences.values_mut().next().unwrap();
    occurrence.clauses = vec![vec![invalid].into_boxed_slice()].into_boxed_slice();
    occurrence.recipe = occurrence.clauses.clone();
    let owner = retained_graph_checked_owner(&snapshot, producer);
    assert_eq!(
        validate_retained_projections(&snapshot, &control, &owner),
        retained_graph_rejection(super::super::retained::ReplayIncompatibility::InvalidRecipe)
    );
}

#[test]
fn retained_checked_graph_rejects_changed_projection_coverage() {
    let (_session, snapshot, control) = prepared_script(RETAINED_GRAPH_SCRIPT);
    let mut producer = retained_graph_producer(&snapshot, &control);
    let key = retained_graph_key(&producer, Operator::And);
    let recipe = producer.recipes.get_mut(&key).unwrap();
    assert!(recipe.coverage.is_some());
    recipe.coverage_recipe = None;
    let owner = retained_graph_checked_owner(&snapshot, producer);
    assert_eq!(
        validate_retained_projections(&snapshot, &control, &owner),
        retained_graph_rejection(super::super::retained::ReplayIncompatibility::InvalidRecipe)
    );
}

#[test]
fn retained_checked_graph_rejects_changed_occurrence_coverage() {
    let (_session, snapshot, control) = prepared_script(RETAINED_GRAPH_SCRIPT);
    let mut producer = retained_graph_producer(&snapshot, &control);
    let occurrence = producer.occurrences.values_mut().next().unwrap();
    assert_ne!(occurrence.coverage, ArtifactId::LOCAL);
    occurrence.coverage_recipe = ArtifactId::LOCAL;
    let owner = retained_graph_checked_owner(&snapshot, producer);
    assert_eq!(
        validate_retained_projections(&snapshot, &control, &owner),
        retained_graph_rejection(super::super::retained::ReplayIncompatibility::InvalidRecipe)
    );
}

#[test]
fn retained_checked_graph_rejects_foreign_occurrence_term() {
    let (_session, snapshot, control) = prepared_script(RETAINED_GRAPH_SCRIPT);
    let (_foreign_session, foreign, foreign_control) = prepared_script(RETAINED_GRAPH_SCRIPT);
    let foreign_dag = Dag::build(&foreign, &foreign_control).unwrap();
    let mut producer = retained_graph_producer(&snapshot, &control);
    producer.occurrences.values_mut().next().unwrap().term = foreign_dag.ir_id(0);
    let owner = retained_graph_checked_owner(&snapshot, producer);
    assert_eq!(
        validate_retained_projections(&snapshot, &control, &owner),
        retained_graph_rejection(super::super::retained::ReplayIncompatibility::AlienRecipe)
    );
}

#[test]
fn retained_checked_graph_accepts_real_tables_read_only() {
    let (_session, snapshot, control) = prepared_script(RETAINED_GRAPH_SCRIPT);
    let producer = retained_graph_producer(&snapshot, &control);
    let owner = retained_graph_checked_owner(&snapshot, producer);
    let before = (
        owner.solver.num_vars(),
        owner.projections.clone(),
        owner.gates.len(),
        owner.recipes.len(),
    );
    assert_eq!(
        validate_retained_projections(&snapshot, &control, &owner),
        Ok(())
    );
    assert_eq!(
        before,
        (
            owner.solver.num_vars(),
            owner.projections.clone(),
            owner.gates.len(),
            owner.recipes.len()
        )
    );
    assert_eq!(owner.solver.certificate.checker.emitted_step_count(), 0);
}

#[test]
fn retained_disabled_graph_skips_checked_census() {
    let (_session, snapshot, control) = prepared_script(RETAINED_GRAPH_SCRIPT);
    let mut owner = retained_graph_producer(&snapshot, &control);
    let key = retained_graph_key(&owner, Operator::And);
    owner.recipes.get_mut(&key).unwrap().prerequisites = Box::new([]);
    assert_eq!(
        validate_retained_projections(&snapshot, &control, &owner),
        Ok(())
    );
}

#[test]
fn retained_checked_graph_accepts_fixed_flattened_and_off_dag_tables() {
    for script in [
        "(set-logic QF_UF)(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-const p Bool)(declare-fun f (Bool) U)(assert (= (f (not p)) (ite p a b)))(check-sat)",
        "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(declare-const r Bool)(declare-fun g (Bool) Bool)(assert (g (and p (and q r))))(check-sat)",
    ] {
        let (mut session, snapshot, control) = prepared_script(script);
        let producer = retained_graph_producer(&snapshot, &control);
        let (next, control) = append_prepared(&mut session, "(reset-assertions)(assert true)(check-sat)");
        let owner = retained_graph_checked_owner(&next, producer);
        assert_eq!(validate_retained_projections(&next, &control, &owner), Ok(()));
    }
}

fn retained_graph_sorted_keys(producer: &RetainedEngine) -> Vec<IrId> {
    let mut keys: Vec<_> = producer.recipes.keys().copied().collect();
    keys.sort_unstable();
    keys
}

fn retained_graph_coordinated_edges(
    producer: &mut RetainedEngine,
    from: IrId,
    children: &[(IrId, u8)],
) {
    let recipe = producer.recipes.get_mut(&from).unwrap();
    recipe.prerequisites = children.into();
    recipe.prerequisite_recipe = recipe.prerequisites.clone();
}

fn retained_graph_fingerprint<C: sat::certificate::AttachmentSink>(
    owner: &RetainedEngine<C>,
) -> String {
    let mut rows = Vec::new();
    for (key, value) in &owner.projections {
        rows.push(format!("p:{key:?}:{value:?}"));
    }
    for (key, recipe) in &owner.recipes {
        rows.push(format!(
            "r:{key:?}:{:?}:{:?}:{:?}:{:?}:{:?}:{:?}:{}",
            recipe.identity,
            recipe.fixed_gate,
            recipe.prerequisites,
            recipe.prerequisite_recipe,
            recipe.coverage,
            recipe.coverage_recipe,
            recipe.current_directions
        ));
    }
    for (key, value) in &owner.fixed {
        rows.push(format!("f:{key:?}:{value}"));
    }
    for (id, value) in &owner.occurrences {
        rows.push(format!(
            "o:{id:?}:{:?}:{:?}:{:?}:{:?}:{:?}:{:?}:{:?}",
            value.term,
            value.scope,
            value.artifact,
            value.clauses,
            value.recipe,
            value.coverage,
            value.coverage_recipe
        ));
    }
    for (index, gate) in owner.gates.iter().enumerate() {
        rows.push(format!(
            "g:{index}:{:?}:{:?}:{:?}:{}:{:?}:{:?}",
            gate.kind, gate.output, gate.operands, gate.directions, gate.clauses, gate.coverage
        ));
    }
    for (key, value) in &owner.functions {
        rows.push(format!("fn:{key:?}:{value:?}"));
    }
    for (key, value) in &owner.equalities {
        rows.push(format!("eq:{key:?}:{:?}:{:?}", value.lit, value.terms));
    }
    for &key in owner.projections.keys() {
        rows.push(format!(
            "tn:{key:?}:{:?}",
            owner.solver.theory().term_node(key)
        ));
    }
    for (key, value) in owner.solver.theory().atom_bindings() {
        rows.push(format!("atom:{key:?}:{value:?}"));
    }
    for index in 0..owner.solver.num_vars() {
        rows.push(format!(
            "freeze:{index}:{}",
            owner.solver.is_frozen(Var(index))
        ));
    }
    rows.push(format!(
        "nodes:{}:initialized:{}",
        owner.solver.theory().num_nodes(),
        owner.initialized
    ));
    rows.sort_unstable();
    format!(
        "{:?}:{:?}:{}:{:?}:{:?}:{:?}:{:?}",
        rows,
        owner.funcs,
        owner.next_func,
        owner.bool_atoms,
        owner.theory_atom,
        owner.true_lit,
        owner.solver.replay_storage_for_test()
    )
}

#[test]
fn retained_checked_graph_rejects_long_cycle_in_and_outside_current_dag() {
    for outside in [false, true] {
        let (mut session, snapshot, control) = prepared_script(RETAINED_GRAPH_SCRIPT);
        let mut producer = retained_graph_producer(&snapshot, &control);
        let keys = retained_graph_sorted_keys(&producer);
        assert!(keys.len() >= 3);
        for (&from, &to) in keys[..3].iter().zip(keys[..3].iter().cycle().skip(1)) {
            retained_graph_coordinated_edges(&mut producer, from, &[(to, POS)]);
        }
        let next = if outside {
            append_prepared(&mut session, "(reset-assertions)(assert true)(check-sat)").0
        } else {
            snapshot.clone()
        };
        let owner = retained_graph_checked_owner(&next, producer);
        assert_eq!(
            owner.audit_checked_recipe_graph(&next, &control),
            retained_graph_rejection(super::super::retained::ReplayIncompatibility::CyclicRecipe)
        );
    }
}

#[test]
fn retained_checked_graph_accepts_diamond_and_repeated_edges_without_authentication() {
    let (_session, snapshot, control) = prepared_script(RETAINED_GRAPH_SCRIPT);
    let mut producer = retained_graph_producer(&snapshot, &control);
    let keys = retained_graph_sorted_keys(&producer);
    assert!(keys.len() >= 4);
    for &key in &keys {
        retained_graph_coordinated_edges(&mut producer, key, &[]);
    }
    retained_graph_coordinated_edges(
        &mut producer,
        keys[0],
        &[(keys[1], POS), (keys[2], NEG), (keys[1], BOTH)],
    );
    retained_graph_coordinated_edges(&mut producer, keys[1], &[(keys[3], POS)]);
    retained_graph_coordinated_edges(&mut producer, keys[2], &[(keys[3], NEG)]);
    let owner = retained_graph_checked_owner(&snapshot, producer);
    assert_eq!(
        owner.audit_checked_recipe_graph(&snapshot, &control),
        Ok(())
    );
}

#[test]
fn retained_checked_graph_accepts_coordinated_wrong_sort_parent_and_missing_coverage_without_authentication(
) {
    let (_session, snapshot, control) = prepared_script("(set-logic QF_UF)(declare-sort U 0)(declare-const a U)(declare-const p Bool)(declare-const q Bool)(declare-fun f (Bool) U)(assert (= (f (and p q)) a))(check-sat)");
    let mut producer = retained_graph_producer(&snapshot, &control);
    let boolean = retained_graph_key(&producer, Operator::And);
    let non_boolean = *producer
        .projections
        .iter()
        .find(|(_, stored)| stored.sort != producer.projections[&boolean].sort)
        .unwrap()
        .0;
    for key in retained_graph_sorted_keys(&producer) {
        retained_graph_coordinated_edges(&mut producer, key, &[]);
    }
    retained_graph_coordinated_edges(&mut producer, boolean, &[(non_boolean, BOTH)]);
    let recipe = producer.recipes.get_mut(&boolean).unwrap();
    recipe.coverage = None;
    recipe.coverage_recipe = None;
    let owner = retained_graph_checked_owner(&snapshot, producer);
    assert_eq!(
        validate_retained_projections(&snapshot, &control, &owner),
        Ok(())
    );
}

#[test]
fn retained_checked_graph_accepts_empty_retention_without_authenticating_completeness() {
    let (_session, snapshot, control) = prepared_script(RETAINED_GRAPH_SCRIPT);
    let mut producer = retained_graph_producer(&snapshot, &control);
    *producer = super::super::retained::RetainedTables::default();
    let owner = retained_graph_checked_owner(&snapshot, producer);
    assert_eq!(
        validate_retained_projections(&snapshot, &control, &owner),
        Ok(())
    );
}

#[test]
fn retained_checked_graph_rejects_occurrence_mirror_subset_and_superset() {
    for superset in [false, true] {
        let (_session, snapshot, control) = prepared_script(RETAINED_GRAPH_SCRIPT);
        let mut producer = retained_graph_producer(&snapshot, &control);
        let occurrence = producer.occurrences.values_mut().next().unwrap();
        assert!(!occurrence.recipe.is_empty());
        let mut changed = occurrence.recipe.to_vec();
        if superset {
            changed.push(changed[0].clone());
        } else {
            changed.pop();
        }
        occurrence.recipe = changed.into_boxed_slice();
        let owner = retained_graph_checked_owner(&snapshot, producer);
        assert_eq!(
            owner.audit_checked_recipe_graph(&snapshot, &control),
            retained_graph_rejection(super::super::retained::ReplayIncompatibility::InvalidRecipe)
        );
    }
}

#[test]
fn retained_checked_graph_rejects_prerequisite_direction_zero_and_high_bits() {
    for direction in [0, 4, 128] {
        let (_session, snapshot, control) = prepared_script(RETAINED_GRAPH_SCRIPT);
        let mut producer = retained_graph_producer(&snapshot, &control);
        let key = retained_graph_key(&producer, Operator::And);
        let child = producer.recipes[&key].prerequisites[0].0;
        retained_graph_coordinated_edges(&mut producer, key, &[(child, direction)]);
        let owner = retained_graph_checked_owner(&snapshot, producer);
        assert_eq!(
            validate_retained_projections(&snapshot, &control, &owner),
            retained_graph_rejection(super::super::retained::ReplayIncompatibility::InvalidRecipe)
        );
    }
}

#[test]
fn retained_checked_graph_accepts_projection_and_gate_direction_masks_without_authentication() {
    for direction in [0, 4, 128] {
        for field in [0, 1, 2] {
            let (_session, snapshot, control) = prepared_script(RETAINED_GRAPH_SCRIPT);
            let mut producer = retained_graph_producer(&snapshot, &control);
            let key = retained_graph_key(&producer, Operator::And);
            match field {
                0 => {
                    producer.projections.get_mut(&key).unwrap().directions = direction;
                    producer.recipes.get_mut(&key).unwrap().identity.directions = direction;
                }
                1 => producer.recipes.get_mut(&key).unwrap().current_directions = direction,
                _ => {
                    for gate in &mut producer.gates {
                        gate.directions = direction;
                    }
                }
            }
            let owner = retained_graph_checked_owner(&snapshot, producer);
            assert_eq!(
                validate_retained_projections(&snapshot, &control, &owner),
                Ok(())
            );
        }
    }
}

#[test]
fn retained_checked_graph_accepts_deep_chain_without_recursion() {
    let mut script = String::from("(set-logic QF_UF)");
    for index in 0..4096 {
        script.push_str(&format!("(declare-const p{index} Bool)(assert p{index})"));
    }
    script.push_str("(check-sat)");
    let (_session, snapshot, control) = prepared_script(&script);
    let mut producer = retained_graph_producer(&snapshot, &control);
    let keys = retained_graph_sorted_keys(&producer);
    assert!(keys.len() >= 4096);
    for (index, &key) in keys.iter().enumerate() {
        if let Some(&next) = keys.get(index + 1) {
            retained_graph_coordinated_edges(&mut producer, key, &[(next, POS)]);
        } else {
            retained_graph_coordinated_edges(&mut producer, key, &[]);
        }
    }
    let owner = retained_graph_checked_owner(&snapshot, producer);
    assert_eq!(
        owner.audit_checked_recipe_graph(&snapshot, &control),
        Ok(())
    );
}

#[test]
fn retained_checked_graph_positive_controls_preserve_full_state() {
    for script in [
        RETAINED_GRAPH_SCRIPT,
        "(set-logic QF_UF)(declare-sort U 0)(declare-const a U)(declare-const b U)(declare-const p Bool)(declare-fun f (Bool) U)(assert (= (f (not p)) (ite p a b)))(check-sat)",
        "(set-logic QF_UF)(declare-const p Bool)(declare-const q Bool)(declare-const r Bool)(declare-fun g (Bool) Bool)(declare-fun h (Bool) Bool)(assert (g (and p (and q r))))(assert (h (and q r)))(check-sat)",
    ] {
        let (mut session, snapshot, control) = prepared_script(script);
        let producer = retained_graph_producer(&snapshot, &control);
        let owner = retained_graph_checked_owner(&snapshot, producer);
        let before = retained_graph_fingerprint(&owner);
        assert_eq!(validate_retained_projections(&snapshot, &control, &owner), Ok(()));
        assert_eq!(retained_graph_fingerprint(&owner), before);
        assert_eq!(owner.solver.certificate.checker.emitted_step_count(), 0);
        let (next, next_control) = append_prepared(&mut session, "(reset-assertions)(assert true)(check-sat)");
        let off_dag_before = retained_graph_fingerprint(&owner);
        assert_eq!(validate_retained_projections(&next, &next_control, &owner), Ok(()));
        assert_eq!(retained_graph_fingerprint(&owner), off_dag_before);
        assert_eq!(owner.solver.certificate.checker.emitted_step_count(), 0);
    }
}
