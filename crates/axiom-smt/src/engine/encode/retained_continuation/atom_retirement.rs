use super::*;
use crate::engine::hash::{FxHashMap, FxHashSet};
use crate::engine::theory::{TheoryHub, UfOnly};

fn refused() -> RepeatFailure {
    RepeatFailure::Readiness(ReadinessFailure::Providers)
}

fn references(literals: &[Lit], variables: &FxHashSet<Var>) -> bool {
    literals
        .iter()
        .any(|literal| variables.contains(&literal.var()))
}

pub(super) fn retire_unobserved_atoms(
    owner: &mut Owner<'_, sat::certificate::NoLrat>,
    snapshot: &QuerySnapshot,
    control: &CheckControl,
) -> Result<(), RepeatFailure> {
    let producers = owner.solver.theory().producers_by_variable();
    let sink = &owner.solver.certificate;
    let map = sink.current_map.as_ref().ok_or_else(refused)?;
    let stream = sink.replay_stream.as_ref().ok_or_else(refused)?;
    let mut variables = FxHashSet::default();
    for variable in owner.solver.current_theory_variables() {
        control.poll().map_err(repeat_stopped)?;
        if map.accepted_variable(variable, stream).is_ok() {
            continue;
        }
        let Some(&(kind, literal)) = producers.get(&variable) else {
            continue;
        };
        if literal.is_negated() {
            continue;
        }
        let absent = match kind {
            AtomKind::Boolean(term) => snapshot.ir_term(term).is_none(),
            AtomKind::Equality(left, right) => {
                snapshot.ir_term(left).is_none() || snapshot.ir_term(right).is_none()
            }
        };
        if absent {
            variables.insert(variable);
        }
    }
    if variables.is_empty() {
        return Ok(());
    }
    #[cfg(test)]
    inject_for_test(owner, snapshot, &variables);
    {
        let candidates: Vec<Var> = variables.iter().copied().collect();
        let theory_answers = owner.solver.can_retire_theory_variables(&candidates);
        let atom_answers = owner.solver.theory().can_retire_atom_variables(&candidates);
        for ((_, &theory_ok), &atom_ok) in candidates.iter().zip(&theory_answers).zip(&atom_answers)
        {
            control.poll().map_err(repeat_stopped)?;
            if !theory_ok || !atom_ok {
                return Err(refused());
            }
        }
    }
    if owner
        .solver
        .physical_mentions_variables(&variables, control)
        .map_err(|error| RepeatFailure::Execution(error.into()))?
    {
        return Err(refused());
    }
    if owner
        .solver
        .retained_root_mentions_variables(&variables, control)
        .map_err(repeat_stopped)?
    {
        return Err(refused());
    }
    let initial_keys = seed_initial_keys(owner.solver.theory(), &variables, control)?;
    let (invalid_variables, invalid_gates, invalid_keys) = invalidation_closure(
        &owner.gates,
        &owner.projections,
        &owner.recipes,
        &variables,
        &initial_keys,
        control,
    )?;
    for (&id, occurrence) in &owner.occurrences {
        control.poll().map_err(repeat_stopped)?;
        if snapshot.contains_assertion(id)
            && occurrence
                .clauses
                .iter()
                .chain(&occurrence.recipe)
                .any(|clause| references(clause, &invalid_variables))
        {
            return Err(refused());
        }
    }
    for &key in &invalid_keys {
        control.poll().map_err(repeat_stopped)?;
        if snapshot.ir_term(key).is_some() {
            return Err(refused());
        }
    }
    control.poll().map_err(repeat_stopped)?;
    owner
        .projections
        .retain(|key, _| !invalid_keys.contains(key));
    owner.recipes.retain(|key, _| !invalid_keys.contains(key));
    owner
        .fixed
        .retain(|key, index| !invalid_keys.contains(key) && !invalid_gates.contains(index));
    for &index in &invalid_gates {
        owner.gates[index].coverage = [None; 2];
    }
    owner
        .equalities
        .retain(|_, equality| !invalid_variables.contains(&equality.lit.var()));
    for literal in &mut owner.bool_atoms {
        if *literal != NO_LIT && invalid_variables.contains(&literal.var()) {
            *literal = NO_LIT;
        }
    }
    let mut ordered: Vec<_> = variables.into_iter().collect();
    ordered.sort_unstable();
    if !owner.solver.theory_mut().retire_atom_variables(&ordered)
        || !owner.solver.retire_theory_variables(&ordered)
    {
        return Err(refused());
    }
    for variable in ordered {
        control.poll().map_err(repeat_stopped)?;
        owner.theory_atom[variable.index()] = false;
        #[cfg(test)]
        OBSERVATION.with(|state| state.borrow_mut().retired_atoms.push(variable));
    }
    #[cfg(test)]
    OBSERVATION.with(|state| {
        state
            .borrow_mut()
            .invalidated_projections
            .extend(invalid_keys);
    });
    Ok(())
}

/// The initial invalid keys: the Boolean atom keys naming the variables being retired, built
/// by one pass over the atom table plus one map read per variable.
pub(super) fn seed_initial_keys(
    theory: &TheoryHub<UfOnly>,
    variables: &FxHashSet<Var>,
    control: &CheckControl,
) -> Result<FxHashSet<IrId>, RepeatFailure> {
    let by_variable = theory.atom_kinds_by_variable(variables);
    let mut keys = FxHashSet::default();
    for &variable in variables {
        control.poll().map_err(repeat_stopped)?;
        for kind in by_variable.get(&variable).into_iter().flatten() {
            if let AtomKind::Boolean(key) = kind {
                keys.insert(*key);
            }
        }
    }
    #[cfg(debug_assertions)]
    {
        let mut reference = FxHashSet::default();
        for &variable in variables {
            for kind in theory.atom_kinds_for_variable(variable) {
                if let AtomKind::Boolean(key) = kind {
                    reference.insert(key);
                }
            }
        }
        debug_assert_eq!(
            keys, reference,
            "seeded keys diverge from the per-variable scan reference"
        );
    }
    Ok(keys)
}

/// The three closed sets: invalid variables, invalid gate indices, invalid keys.
pub(super) type InvalidationSets = (FxHashSet<Var>, FxHashSet<usize>, FxHashSet<IrId>);

/// Computes the three closed sets under
/// "a gate is invalid when its output, an operand, or a clause literal names
/// an invalid variable; a projection is invalid when its literal names an
/// invalid variable or it reads an invalid gate; a recipe is invalid when
/// its fixed gate or any prerequisite key is invalid."
///
/// Every gate and every reference is visited a bounded number of times: the
/// reverse index from variable to the gates that mention it is built in one
/// scan, each variable enters the worklist at most once, and each gate is
/// tested at most once per variable it mentions. Projections are checked
/// once against the sorted invalid gate indices; recipes close through a
/// worklist over the prerequisite reverse index, each recipe invalidated at
/// most once. There is no rounds multiplier: nothing here scans all gates
/// again per new invalid variable.
pub(super) fn invalidation_closure(
    gates: &[GateRecipe],
    projections: &FxHashMap<IrId, StoredProjection>,
    recipes: &FxHashMap<IrId, ProjectionRecipe>,
    variables: &FxHashSet<Var>,
    initial_keys: &FxHashSet<IrId>,
    control: &CheckControl,
) -> Result<InvalidationSets, RepeatFailure> {
    let mut mention: FxHashMap<Var, Vec<usize>> = FxHashMap::default();
    for (index, gate) in gates.iter().enumerate() {
        mention.entry(gate.output.var()).or_default().push(index);
        for literal in &gate.operands {
            mention.entry(literal.var()).or_default().push(index);
        }
        for clause in gate.clauses.iter().flatten() {
            for literal in clause {
                mention.entry(literal.var()).or_default().push(index);
            }
        }
    }
    let mut invalid_variables = variables.clone();
    let mut invalid_gates = FxHashSet::default();
    let mut worklist: Vec<Var> = variables.iter().copied().collect();
    while let Some(variable) = worklist.pop() {
        control.poll().map_err(repeat_stopped)?;
        for &index in mention.get(&variable).into_iter().flatten() {
            if !invalid_gates.contains(&index) {
                invalid_gates.insert(index);
                let output = gates[index].output.var();
                if !invalid_variables.contains(&output) {
                    invalid_variables.insert(output);
                    worklist.push(output);
                }
            }
        }
    }
    let mut invalid_keys = initial_keys.clone();
    let mut invalid_gate_indices: Vec<usize> = invalid_gates.iter().copied().collect();
    invalid_gate_indices.sort_unstable();
    for (key, projection) in projections {
        control.poll().map_err(repeat_stopped)?;
        let (start, end) = projection.gates;
        let slot = invalid_gate_indices.partition_point(|&index| index < start);
        if (projection.lit != NO_LIT && invalid_variables.contains(&projection.lit.var()))
            || (slot < invalid_gate_indices.len() && invalid_gate_indices[slot] < end)
        {
            invalid_keys.insert(*key);
        }
    }
    let mut parents: FxHashMap<IrId, Vec<IrId>> = FxHashMap::default();
    for (key, recipe) in recipes {
        for &(child, _) in recipe
            .prerequisites
            .iter()
            .chain(&recipe.prerequisite_recipe)
        {
            parents.entry(child).or_default().push(*key);
        }
    }
    // Every key invalid so far, seeded or reached through a projection, has
    // parents to visit.
    let mut keylist: Vec<IrId> = invalid_keys.iter().copied().collect();
    for (key, recipe) in recipes {
        control.poll().map_err(repeat_stopped)?;
        if recipe
            .fixed_gate
            .is_some_and(|index| invalid_gates.contains(&index))
            && !invalid_keys.contains(key)
        {
            invalid_keys.insert(*key);
            keylist.push(*key);
        }
    }
    while let Some(key) = keylist.pop() {
        control.poll().map_err(repeat_stopped)?;
        for &parent in parents.get(&key).into_iter().flatten() {
            if !invalid_keys.contains(&parent) {
                invalid_keys.insert(parent);
                keylist.push(parent);
            }
        }
    }
    #[cfg(debug_assertions)]
    {
        let (ref_variables, ref_gates, ref_keys) =
            fixed_point_reference(gates, projections, recipes, variables, initial_keys);
        debug_assert_eq!(
            invalid_variables, ref_variables,
            "closure variables diverge from the fixed-point reference"
        );
        debug_assert_eq!(
            invalid_gates, ref_gates,
            "closure gates diverge from the fixed-point reference"
        );
        debug_assert_eq!(
            invalid_keys, ref_keys,
            "closure keys diverge from the fixed-point reference"
        );
    }
    Ok((invalid_variables, invalid_gates, invalid_keys))
}

/// The fixed-point form the closure replaces, kept as the reference: each
/// round scans every gate, projection, and recipe for a reference to an
/// invalid variable, gate, or key until nothing changes. Debug builds only.
#[cfg(debug_assertions)]
fn fixed_point_reference(
    gates: &[GateRecipe],
    projections: &FxHashMap<IrId, StoredProjection>,
    recipes: &FxHashMap<IrId, ProjectionRecipe>,
    variables: &FxHashSet<Var>,
    initial_keys: &FxHashSet<IrId>,
) -> InvalidationSets {
    let mut invalid_variables = variables.clone();
    let mut invalid_gates = FxHashSet::default();
    let mut invalid_keys = initial_keys.clone();
    loop {
        let before = (
            invalid_variables.len(),
            invalid_gates.len(),
            invalid_keys.len(),
        );
        for (index, gate) in gates.iter().enumerate() {
            if invalid_variables.contains(&gate.output.var())
                || references(&gate.operands, &invalid_variables)
                || gate
                    .clauses
                    .iter()
                    .flatten()
                    .any(|clause| references(clause, &invalid_variables))
            {
                invalid_gates.insert(index);
                invalid_variables.insert(gate.output.var());
            }
        }
        for (&key, projection) in projections {
            if (projection.lit != NO_LIT && invalid_variables.contains(&projection.lit.var()))
                || (projection.gates.0..projection.gates.1)
                    .any(|index| invalid_gates.contains(&index))
            {
                invalid_keys.insert(key);
            }
        }
        for (&key, recipe) in recipes {
            if recipe
                .fixed_gate
                .is_some_and(|index| invalid_gates.contains(&index))
                || recipe
                    .prerequisites
                    .iter()
                    .chain(&recipe.prerequisite_recipe)
                    .any(|(child, _)| invalid_keys.contains(child))
            {
                invalid_keys.insert(key);
            }
        }
        if before
            == (
                invalid_variables.len(),
                invalid_gates.len(),
                invalid_keys.len(),
            )
        {
            break;
        }
    }
    (invalid_variables, invalid_gates, invalid_keys)
}

#[cfg(test)]
fn inject_for_test(
    owner: &mut Owner<'_, sat::certificate::NoLrat>,
    snapshot: &QuerySnapshot,
    variables: &FxHashSet<Var>,
) {
    let selected = FAULT.with(|fault| *fault.borrow());
    let Some(Fault::AtomRetirement(field)) = selected else {
        return;
    };
    if !hit_fault(Fault::AtomRetirement(field)) {
        return;
    }
    let variable = *variables.iter().min().unwrap();
    OBSERVATION.with(|state| state.borrow_mut().phase = "atom_retirement");
    match field {
        0 | 1 => owner
            .solver
            .inject_atom_retirement_consumer_for_test(variable, field == 1),
        2 => {
            let (_, occurrence) = owner
                .occurrences
                .iter_mut()
                .find(|(id, _)| snapshot.contains_assertion(**id))
                .unwrap();
            occurrence.clauses = Box::new([Box::new([variable.pos()])]);
            occurrence.recipe = occurrence.clauses.clone();
        }
        3 => {
            let key = snapshot.ir_query_ids().unwrap().iter().next().unwrap();
            let (_, identity) = owner
                .projections
                .iter()
                .find(|(_, projection)| projection.lit.var() == variable)
                .unwrap();
            let identity = *identity;
            owner.projections.insert(key, identity);
            owner.recipes.insert(
                key,
                ProjectionRecipe {
                    fixed_gate: None,
                    identity,
                    prerequisites: Box::new([]),
                    prerequisite_recipe: Box::new([]),
                    coverage: None,
                    coverage_recipe: None,
                    current_directions: 0,
                },
            );
        }
        4..=8 | 12..=17 | 23..=24 => owner
            .solver
            .inject_atom_retirement_state_for_test(variable, field),
        9..=11 | 18..=22 => owner
            .solver
            .theory_mut()
            .inject_atom_retirement_state_for_test(variable, field),
        _ => unreachable!(),
    }
}
