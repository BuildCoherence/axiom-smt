use crate::check_control::CheckControl;
use crate::engine::euf::NodeId;
use crate::engine::hash::{FxHashMap, FxHashSet};
use crate::term::{Declaration, Operator, Sort, Term};

use super::plugin::ModelSnapshot;
use super::Input;

#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub(crate) enum ValueNode {
    Bool(bool),
    Uninterp {
        sort: Sort,
        ordinal: u32,
    },
    Datatype {
        instance: usize,
        constructor: usize,
        fields: Vec<usize>,
    },
}

#[derive(Clone, Debug)]
pub(crate) struct FunctionInterpretation {
    pub(crate) declaration: Declaration,
    pub(crate) default: usize,
    pub(crate) rows: Vec<(Vec<usize>, usize)>,
}

#[derive(Clone, Debug)]
pub(crate) struct SelectorInterpretation {
    pub(crate) declaration: Declaration,
    pub(crate) default: usize,
    pub(crate) rows: Vec<(usize, usize)>,
}

#[derive(Clone, Debug)]
pub(crate) struct FlatModel {
    pub(crate) nodes: Vec<ValueNode>,
    pub(crate) term_values: FxHashMap<Term, usize>,
    pub(crate) constants: Vec<(Term, usize)>,
    pub(crate) functions: Vec<FunctionInterpretation>,
    pub(crate) selectors: Vec<SelectorInterpretation>,
    /// The value of each datatype instance that a symbol the model does not fix takes.
    pub(crate) defaults: Vec<usize>,
}

struct Forest<'a> {
    nodes: Vec<ValueNode>,
    interned: FxHashMap<ValueNode, usize>,
    control: Option<&'a CheckControl>,
    budget: usize,
    work: usize,
}

impl<'a> Forest<'a> {
    fn new(control: Option<&'a CheckControl>, budget: usize) -> Self {
        Self {
            nodes: Vec::new(),
            interned: FxHashMap::default(),
            control,
            budget,
            work: 0,
        }
    }

    fn tick(&mut self) -> Result<(), String> {
        if self.work.is_multiple_of(1024) {
            if let Some(control) = self.control {
                control
                    .poll()
                    .map_err(|reason| format!("model stopped: {reason:?}"))?;
            }
        }
        self.work = self
            .work
            .checked_add(1)
            .ok_or("model work count overflow")?;
        Ok(())
    }

    fn intern(&mut self, value: ValueNode) -> Result<usize, String> {
        self.tick()?;
        if let Some(&id) = self.interned.get(&value) {
            return Ok(id);
        }
        if self.nodes.len() >= self.budget {
            return Err(format!("model node bound {}", self.budget));
        }
        let id = self.nodes.len();
        self.nodes.push(value.clone());
        self.interned.insert(value, id);
        Ok(id)
    }
}

fn scalar_default(sort: Sort, bool_sort: Sort, forest: &mut Forest<'_>) -> Result<usize, String> {
    if sort == bool_sort {
        forest.intern(ValueNode::Bool(false))
    } else {
        forest.intern(ValueNode::Uninterp { sort, ordinal: 0 })
    }
}

fn defaults(input: &Input, forest: &mut Forest<'_>) -> Result<Vec<usize>, String> {
    let bool_sort = input.term(input.true_id).sort;
    let mut values = vec![None; input.signature.sorts.len()];
    loop {
        let mut changed = false;
        for (instance, sort) in input.signature.sorts.iter().enumerate() {
            forest.tick()?;
            if values[instance].is_some() {
                continue;
            }
            for (constructor, signature) in sort.constructors.iter().enumerate() {
                if !signature.fields.iter().all(|&field| {
                    input
                        .signature
                        .sort_index(field)
                        .is_none_or(|index| values[index].is_some())
                }) {
                    continue;
                }
                let mut fields = Vec::new();
                for &field in &signature.fields {
                    fields.push(if let Some(index) = input.signature.sort_index(field) {
                        values[index].unwrap()
                    } else {
                        scalar_default(field, bool_sort, forest)?
                    });
                }
                values[instance] = Some(forest.intern(ValueNode::Datatype {
                    instance,
                    constructor,
                    fields,
                })?);
                changed = true;
                break;
            }
        }
        if values.iter().all(Option::is_some) {
            return Ok(values.into_iter().map(Option::unwrap).collect());
        }
        if !changed {
            return Err("datatype declaration has no finite ground value".into());
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
struct Step {
    instance: usize,
    constructor: usize,
    field: usize,
}

struct InfinitePath {
    steps: Vec<Step>,
    terminal: Terminal,
}

enum Terminal {
    Ordinary(Sort),
    Cycle(usize),
}

fn infinite_path(
    input: &Input,
    instance: usize,
    constructor: usize,
) -> Result<InfinitePath, String> {
    let bool_sort = input.term(input.true_id).sort;
    let mut steps = Vec::new();
    let mut seen = FxHashMap::default();
    let mut at = instance;
    let mut choice = constructor;
    loop {
        if let Some(&cycle) = seen.get(&at) {
            return Ok(InfinitePath {
                steps,
                terminal: Terminal::Cycle(cycle),
            });
        }
        seen.insert(at, steps.len());
        let signature = &input.signature.sorts[at].constructors[choice];
        let field = signature
            .fields
            .iter()
            .position(|&sort| {
                sort != bool_sort
                    && input
                        .signature
                        .sort_index(sort)
                        .is_none_or(|index| !input.signature.sorts[index].finite)
            })
            .ok_or("infinite constructor has no infinite field")?;
        steps.push(Step {
            instance: at,
            constructor: choice,
            field,
        });
        let sort = signature.fields[field];
        let Some(next) = input.signature.sort_index(sort) else {
            return Ok(InfinitePath {
                steps,
                terminal: Terminal::Ordinary(sort),
            });
        };
        at = next;
        choice = input.signature.sorts[at]
            .constructors
            .iter()
            .position(|constructor| !constructor.finite)
            .ok_or("infinite datatype has no infinite constructor")?;
    }
}

fn wrap(
    input: &Input,
    step: Step,
    child: usize,
    defaults: &[usize],
    forest: &mut Forest<'_>,
) -> Result<usize, String> {
    let signature = &input.signature.sorts[step.instance].constructors[step.constructor];
    let bool_sort = input.term(input.true_id).sort;
    let mut fields = Vec::new();
    for (index, &sort) in signature.fields.iter().enumerate() {
        fields.push(if index == step.field {
            child
        } else if let Some(instance) = input.signature.sort_index(sort) {
            defaults[instance]
        } else {
            scalar_default(sort, bool_sort, forest)?
        });
    }
    forest.intern(ValueNode::Datatype {
        instance: step.instance,
        constructor: step.constructor,
        fields,
    })
}

fn fresh_holes(
    input: &Input,
    snapshot: &ModelSnapshot,
    root_sorts: &FxHashMap<NodeId, Sort>,
    defaults: &[usize],
    forest: &mut Forest<'_>,
) -> Result<FxHashMap<NodeId, usize>, String> {
    let mut negatives = FxHashMap::<NodeId, FxHashSet<usize>>::default();
    for (index, tester) in input.testers.iter().enumerate() {
        if snapshot.testers[index] == Some(false) {
            negatives
                .entry(snapshot.roots[&tester.argument])
                .or_default()
                .insert(tester.constructor_index);
        } else if snapshot.testers[index] == Some(true)
            && !snapshot
                .constructors
                .contains_key(&snapshot.roots[&tester.argument])
        {
            return Err("true tester has no reconstructed constructor".into());
        }
    }
    let mut holes: Vec<_> = root_sorts
        .iter()
        .filter_map(|(&root, &sort)| {
            input
                .signature
                .sort_index(sort)
                .filter(|_| !snapshot.constructors.contains_key(&root))
                .map(|instance| (root, instance))
        })
        .collect();
    holes.sort_unstable();
    let spacing = snapshot
        .constructors
        .len()
        .checked_add(
            input
                .signature
                .sorts
                .len()
                .checked_mul(2)
                .ok_or("model spacing overflow")?,
        )
        .and_then(|value| value.checked_add(1))
        .ok_or("model spacing overflow")?;
    let minimum = spacing;
    let ordinary_base = root_sorts
        .keys()
        .map(|root| root.0)
        .max()
        .unwrap_or_default()
        .checked_add(1)
        .ok_or("model ordinal overflow")?;
    let mut pumps = FxHashMap::<Vec<Step>, Vec<usize>>::default();
    let mut values = FxHashMap::default();
    for (index, (root, instance)) in holes.into_iter().enumerate() {
        forest.tick()?;
        if input.signature.sorts[instance].finite {
            return Err("finite datatype class was not split".into());
        }
        let excluded = negatives.get(&root);
        let constructor = input.signature.sorts[instance]
            .constructors
            .iter()
            .enumerate()
            .find_map(|(index, constructor)| {
                (!constructor.finite && !excluded.is_some_and(|excluded| excluded.contains(&index)))
                    .then_some(index)
            })
            .ok_or("opaque class has no allowed infinite constructor")?;
        let path = infinite_path(input, instance, constructor)?;
        let value = match path.terminal {
            Terminal::Ordinary(sort) => {
                let ordinal = ordinary_base
                    .checked_add(u32::try_from(index).map_err(|_| "model ordinal capacity")?)
                    .ok_or("model ordinal overflow")?;
                let mut value = forest.intern(ValueNode::Uninterp { sort, ordinal })?;
                for &step in path.steps.iter().rev() {
                    value = wrap(input, step, value, defaults, forest)?;
                }
                value
            }
            Terminal::Cycle(at) => {
                let cycle = path.steps[at..].to_vec();
                let repetitions = spacing
                    .checked_mul(index)
                    .and_then(|value| value.checked_add(minimum))
                    .ok_or("model depth overflow")?;
                let sequence = pumps
                    .entry(cycle.clone())
                    .or_insert_with(|| vec![defaults[cycle[0].instance]]);
                while sequence.len() <= repetitions {
                    let mut value = *sequence.last().unwrap();
                    for &step in cycle.iter().rev() {
                        value = wrap(input, step, value, defaults, forest)?;
                    }
                    sequence.push(value);
                }
                let mut value = sequence[repetitions];
                for &step in path.steps[..at].iter().rev() {
                    value = wrap(input, step, value, defaults, forest)?;
                }
                value
            }
        };
        values.insert(root, value);
    }
    Ok(values)
}

fn root_values(
    input: &Input,
    snapshot: &ModelSnapshot,
    defaults: &[usize],
    forest: &mut Forest<'_>,
) -> Result<FxHashMap<NodeId, usize>, String> {
    let mut root_sorts = FxHashMap::default();
    for (&id, &root) in &snapshot.roots {
        let sort = *snapshot.sorts.get(&id).ok_or("model term has no sort")?;
        if root_sorts
            .insert(root, sort)
            .is_some_and(|previous| previous != sort)
        {
            return Err("equality class contains different sorts".into());
        }
    }
    let bool_sort = input.term(input.true_id).sort;
    let true_root = snapshot.roots[&input.true_id];
    let false_root = snapshot.roots[&input.false_id];
    if true_root == false_root {
        return Err("model identifies true and false".into());
    }
    let mut values = fresh_holes(input, snapshot, &root_sorts, defaults, forest)?;
    for (&root, &sort) in &root_sorts {
        forest.tick()?;
        if input.signature.sort_index(sort).is_some() {
            continue;
        }
        let value = if sort == bool_sort {
            if root == true_root {
                ValueNode::Bool(true)
            } else if root == false_root {
                ValueNode::Bool(false)
            } else {
                return Err("Boolean class has no truth value".into());
            }
        } else {
            ValueNode::Uninterp {
                sort,
                ordinal: root.0,
            }
        };
        values.insert(root, forest.intern(value)?);
    }
    let mut active = FxHashSet::default();
    let mut constructors: Vec<_> = snapshot.constructors.keys().copied().collect();
    constructors.sort_unstable();
    for start in constructors {
        if values.contains_key(&start) {
            continue;
        }
        let mut pending = vec![(start, false)];
        while let Some((root, ready)) = pending.pop() {
            forest.tick()?;
            if values.contains_key(&root) {
                continue;
            }
            let index = *snapshot
                .constructors
                .get(&root)
                .ok_or("datatype model dependency has no constructor or hole")?;
            let constructor = &input.constructors[index];
            if !ready {
                if !active.insert(root) {
                    return Err("datatype constructor model contains a cycle".into());
                }
                pending.push((root, true));
                for &argument in constructor.arguments.iter().rev() {
                    let argument_root = snapshot.roots[&argument];
                    if !values.contains_key(&argument_root) {
                        pending.push((argument_root, false));
                    }
                }
            } else {
                let fields: Result<Vec<_>, _> = constructor
                    .arguments
                    .iter()
                    .map(|argument| {
                        values
                            .get(&snapshot.roots[argument])
                            .copied()
                            .ok_or("constructor field value missing")
                    })
                    .collect();
                let value = forest.intern(ValueNode::Datatype {
                    instance: constructor.sort_index,
                    constructor: constructor.constructor_index,
                    fields: fields?,
                })?;
                values.insert(root, value);
                active.remove(&root);
            }
        }
    }
    let mut reverse = FxHashMap::default();
    for (&root, &value) in &values {
        if root_sorts[&root] == bool_sort {
            continue;
        }
        if reverse
            .insert(value, root)
            .is_some_and(|previous| previous != root)
        {
            return Err("distinct equality classes collapsed to one model value".into());
        }
    }
    Ok(values)
}

fn value_default(
    input: &Input,
    sort: Sort,
    defaults: &[usize],
    forest: &mut Forest<'_>,
) -> Result<usize, String> {
    if let Some(instance) = input.signature.sort_index(sort) {
        Ok(defaults[instance])
    } else {
        scalar_default(sort, input.term(input.true_id).sort, forest)
    }
}

pub(crate) fn build_with_control(
    input: &Input,
    snapshot: &ModelSnapshot,
    control: &CheckControl,
    budget: usize,
) -> Result<FlatModel, String> {
    build_inner(input, snapshot, Some(control), budget)
}

fn build_inner(
    input: &Input,
    snapshot: &ModelSnapshot,
    control: Option<&CheckControl>,
    budget: usize,
) -> Result<FlatModel, String> {
    let mut forest = Forest::new(control, budget);
    let defaults = defaults(input, &mut forest)?;
    let values = root_values(input, snapshot, &defaults, &mut forest)?;
    let mut term_values = FxHashMap::default();
    for term in &input.terms {
        if let Some(root) = snapshot.roots.get(&term.id) {
            term_values.insert(
                term.term,
                *values.get(root).ok_or("bound term has no model value")?,
            );
        }
    }
    let mut constructors = FxHashSet::default();
    let mut testers = FxHashSet::default();
    let mut selectors = FxHashMap::default();
    for (instance, sort) in input.signature.sorts.iter().enumerate() {
        for (constructor, signature) in sort.constructors.iter().enumerate() {
            constructors.insert(signature.declaration);
            testers.insert(signature.tester);
            for (field, &selector) in signature.selectors.iter().enumerate() {
                selectors.insert(selector, (instance, constructor, field));
            }
        }
    }
    let mut constants = Vec::new();
    let mut function_rows = FxHashMap::<Declaration, FxHashMap<Vec<usize>, usize>>::default();
    let mut selector_rows = FxHashMap::<Declaration, FxHashMap<usize, usize>>::default();
    for term in &input.terms {
        forest.tick()?;
        let Operator::Apply(declaration) = term.operator else {
            continue;
        };
        let Some(&value) = term_values.get(&term.term) else {
            continue;
        };
        if constructors.contains(&declaration) || testers.contains(&declaration) {
            continue;
        }
        if let Some(&(instance, constructor, field)) = selectors.get(&declaration) {
            if term.arguments.len() != 1 {
                return Err("selector model sample has wrong arity".into());
            }
            let argument = term_values[&input.term(term.arguments[0]).term];
            let ValueNode::Datatype {
                instance: actual_instance,
                constructor: actual_constructor,
                fields,
            } = &forest.nodes[argument]
            else {
                return Err("selector model sample has no datatype argument".into());
            };
            if *actual_instance != instance {
                return Err("selector model sample has wrong instance".into());
            }
            if *actual_constructor == constructor {
                if fields.get(field) != Some(&value) {
                    return Err("matching selector does not project its field".into());
                }
            } else if selector_rows
                .entry(declaration)
                .or_default()
                .insert(argument, value)
                .is_some_and(|previous| previous != value)
            {
                return Err("wrong-selector function has inconsistent rows".into());
            }
        } else if term.arguments.is_empty() {
            constants.push((term.term, value));
        } else {
            let arguments: Vec<_> = term
                .arguments
                .iter()
                .map(|argument| term_values[&input.term(*argument).term])
                .collect();
            if function_rows
                .entry(declaration)
                .or_default()
                .insert(arguments, value)
                .is_some_and(|previous| previous != value)
            {
                return Err("uninterpreted function has inconsistent rows".into());
            }
        }
    }
    let mut functions = Vec::new();
    for (declaration, rows) in function_rows {
        let term = input
            .terms
            .iter()
            .find(|term| term.operator == Operator::Apply(declaration))
            .unwrap();
        functions.push(FunctionInterpretation {
            declaration,
            default: value_default(input, term.sort, &defaults, &mut forest)?,
            rows: rows.into_iter().collect(),
        });
    }
    let mut interpretations = Vec::new();
    for (declaration, (instance, constructor, field)) in selectors {
        let sort = input.signature.sorts[instance].constructors[constructor].fields[field];
        interpretations.push(SelectorInterpretation {
            declaration,
            default: value_default(input, sort, &defaults, &mut forest)?,
            rows: selector_rows
                .remove(&declaration)
                .unwrap_or_default()
                .into_iter()
                .collect(),
        });
    }
    Ok(FlatModel {
        nodes: forest.nodes,
        term_values,
        constants,
        functions,
        selectors: interpretations,
        defaults,
    })
}

/// The model with its first datatype constant moved to another nullary constructor of its sort:
/// a fault for the tests of the independent evaluation.
#[cfg(feature = "test-panic-injection")]
pub(crate) fn corrupted(mut model: FlatModel, input: &Input) -> FlatModel {
    for entry in 0..model.constants.len() {
        let (term, value) = model.constants[entry];
        let ValueNode::Datatype {
            instance,
            constructor,
            ..
        } = model.nodes[value]
        else {
            continue;
        };
        let constructors = &input.signature.sorts[instance].constructors;
        let Some(other) = (0..constructors.len())
            .find(|&index| index != constructor && constructors[index].fields.is_empty())
        else {
            continue;
        };
        model.nodes.push(ValueNode::Datatype {
            instance,
            constructor: other,
            fields: Vec::new(),
        });
        let moved = model.nodes.len() - 1;
        model.constants[entry].1 = moved;
        model.term_values.insert(term, moved);
        break;
    }
    model
}

impl FlatModel {
    fn value_sort(&self, input: &Input, value: usize) -> Result<Sort, String> {
        match self
            .nodes
            .get(value)
            .ok_or("model value index out of range")?
        {
            ValueNode::Bool(_) => Ok(input.context.bool_sort()),
            ValueNode::Uninterp { sort, .. } => {
                input
                    .context
                    .sort_name(*sort)
                    .map_err(|error| format!("{error:?}"))?;
                if *sort == input.context.bool_sort() || input.signature.sort_index(*sort).is_some()
                {
                    return Err("uninterpreted model value uses a special sort".into());
                }
                Ok(*sort)
            }
            ValueNode::Datatype { instance, .. } => input
                .signature
                .sorts
                .get(*instance)
                .map(|instance| instance.sort)
                .ok_or("model datatype instance out of range".into()),
        }
    }

    pub(crate) fn check_export_shape(&self, input: &Input) -> Result<(), String> {
        for (id, value) in self.nodes.iter().enumerate() {
            self.value_sort(input, id)?;
            if let ValueNode::Datatype {
                instance,
                constructor,
                fields,
            } = value
            {
                let constructor = input.signature.sorts[*instance]
                    .constructors
                    .get(*constructor)
                    .ok_or("model constructor index out of range")?;
                if fields.len() != constructor.fields.len() {
                    return Err("model constructor field arity mismatch".into());
                }
                for (&field, &sort) in fields.iter().zip(&constructor.fields) {
                    if field >= id {
                        return Err("model value forest is not topological".into());
                    }
                    if self.value_sort(input, field)? != sort {
                        return Err("model constructor field sort mismatch".into());
                    }
                }
            }
        }
        for (&term, &value) in &self.term_values {
            if input
                .context
                .term_sort(term)
                .map_err(|error| format!("{error:?}"))?
                != self.value_sort(input, value)?
            {
                return Err("model source term sort mismatch".into());
            }
        }
        let mut constants = FxHashSet::default();
        for &(term, value) in &self.constants {
            if !constants.insert(term) {
                return Err("duplicate model constant key".into());
            }
            let term = input
                .context
                .term(term)
                .map_err(|error| format!("{error:?}"))?;
            if !matches!(term.operator, Operator::Apply(_)) || term.arguments().next().is_some() {
                return Err("model constant key is not nullary".into());
            }
            if term.sort != self.value_sort(input, value)? {
                return Err("model constant sort mismatch".into());
            }
        }
        let mut functions = FxHashSet::default();
        for table in &self.functions {
            if !functions.insert(table.declaration) {
                return Err("duplicate model function table".into());
            }
            let declaration = input
                .context
                .declaration(table.declaration)
                .map_err(|error| format!("{error:?}"))?;
            if declaration.result != self.value_sort(input, table.default)? {
                return Err("model function default sort mismatch".into());
            }
            let mut rows = FxHashMap::default();
            for (arguments, value) in &table.rows {
                if arguments.len() != declaration.arguments.len() {
                    return Err("model function argument arity mismatch".into());
                }
                for (&argument, &sort) in arguments.iter().zip(declaration.arguments) {
                    if self.value_sort(input, argument)? != sort {
                        return Err("model function argument sort mismatch".into());
                    }
                }
                if self.value_sort(input, *value)? != declaration.result {
                    return Err("model function result sort mismatch".into());
                }
                if rows
                    .insert(arguments, *value)
                    .is_some_and(|previous| previous != *value)
                {
                    return Err("model function rows disagree".into());
                }
            }
        }
        let mut selectors = FxHashSet::default();
        for table in &self.selectors {
            if !selectors.insert(table.declaration) {
                return Err("duplicate model selector table".into());
            }
            let mut owner = None;
            for (instance, sort) in input.signature.sorts.iter().enumerate() {
                for (constructor, signature) in sort.constructors.iter().enumerate() {
                    if let Some(field) = signature
                        .selectors
                        .iter()
                        .position(|&declaration| declaration == table.declaration)
                    {
                        if owner
                            .replace((instance, constructor, signature.fields[field]))
                            .is_some()
                        {
                            return Err("selector model table has ambiguous owner".into());
                        }
                    }
                }
            }
            let (instance, constructor, result_sort) =
                owner.ok_or("selector model table has no owner")?;
            if self.value_sort(input, table.default)? != result_sort {
                return Err("model selector default sort mismatch".into());
            }
            let mut rows = FxHashMap::default();
            for &(argument, value) in &table.rows {
                let ValueNode::Datatype {
                    instance: argument_instance,
                    constructor: argument_constructor,
                    ..
                } = self
                    .nodes
                    .get(argument)
                    .ok_or("selector model argument out of range")?
                else {
                    return Err("selector model argument is not a datatype value".into());
                };
                if *argument_instance != instance || *argument_constructor == constructor {
                    return Err("selector model table key is not a wrong-constructor value".into());
                }
                if self.value_sort(input, value)? != result_sort {
                    return Err("model selector result sort mismatch".into());
                }
                if rows
                    .insert(argument, value)
                    .is_some_and(|previous| previous != value)
                {
                    return Err("model selector rows disagree".into());
                }
            }
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use std::rc::Rc;

    use crate::engine::sat::SolveResult;
    use crate::query::{CancellationToken, CheckLimits};

    use super::*;

    fn accepted(source: &str) -> (Rc<Input>, FlatModel) {
        let control = Rc::new(CheckControl::new(&CheckLimits::default()));
        let mut prepared =
            super::super::encode::prepare_solver(source, control.clone(), usize::MAX).unwrap();
        assert_eq!(prepared.solver.theory().datatype().levels(), 0);
        assert_eq!(
            prepared.solver.solve(&[], &mut || control.poll().is_err()),
            SolveResult::Sat
        );
        assert!(prepared.solver.theory().datatype().cost().checks > 0);
        let snapshot = prepared
            .solver
            .theory()
            .datatype()
            .model_snapshot()
            .unwrap();
        let flat = build_with_control(&prepared.input, snapshot, &control, usize::MAX).unwrap();
        flat.check_export_shape(&prepared.input).unwrap();
        (prepared.input, flat)
    }

    #[test]
    fn wrong_selector_export_preserves_the_observed_value() {
        let (input, flat) = accepted("(set-logic QF_DT)(declare-datatype N ((z)(s (p N))))(assert (= (p z) (s z)))(check-sat)");
        let selector = input.signature.sorts[0].constructors[1].selectors[0];
        let table = flat
            .selectors
            .iter()
            .find(|table| table.declaration == selector)
            .unwrap();
        let &(argument, result) = table.rows.first().unwrap();
        assert_eq!(
            flat.nodes[argument],
            ValueNode::Datatype {
                instance: 0,
                constructor: 0,
                fields: Vec::new()
            }
        );
        assert_eq!(
            flat.nodes[result],
            ValueNode::Datatype {
                instance: 0,
                constructor: 1,
                fields: vec![argument]
            }
        );
        assert_ne!(table.default, result);
    }

    #[test]
    fn mutually_recursive_holes_export_distinct_finite_values() {
        let (input, flat) = accepted("(set-logic QF_DT)(declare-datatypes ((A 0)(B 0)) (((az)(ac (ab B))) ((bz)(bc (ba A)))))(declare-const x A)(declare-const y A)(declare-const u B)(declare-const v B)(assert (distinct x y))(assert (distinct u v))(check-sat)");
        assert_eq!(flat.constants.len(), 4);
        let values: FxHashSet<_> = flat.constants.iter().map(|&(_, value)| value).collect();
        assert_eq!(values.len(), 4);
        for &(term, value) in &flat.constants {
            assert_eq!(
                flat.value_sort(&input, value).unwrap(),
                input.context.term_sort(term).unwrap()
            );
            let ValueNode::Datatype {
                constructor,
                fields,
                ..
            } = &flat.nodes[value]
            else {
                panic!("opaque hole has no constructor value")
            };
            assert_eq!(*constructor, 1);
            assert_eq!(fields.len(), 1);
        }
    }

    #[test]
    fn malformed_export_topology_and_tables_are_refused() {
        let (input, flat) = accepted("(set-logic QF_UFDT)(declare-datatype N ((z)(s (p N))))(declare-fun f (N) N)(assert (= (f z) (s z)))(assert (= (p z) (s z)))(check-sat)");
        let boolean = flat
            .nodes
            .iter()
            .position(|node| matches!(node, ValueNode::Bool(_)))
            .unwrap();
        let mut wrong_field_sort = flat.clone();
        let (id, node) = wrong_field_sort
            .nodes
            .iter_mut()
            .enumerate()
            .find(|(_, node)| matches!(node, ValueNode::Datatype { fields, .. } if !fields.is_empty()))
            .unwrap();
        assert!(boolean < id);
        let ValueNode::Datatype { fields, .. } = node else {
            unreachable!()
        };
        fields[0] = boolean;
        assert!(wrong_field_sort
            .check_export_shape(&input)
            .unwrap_err()
            .contains("constructor field sort"));
        let mut cycle = flat.clone();
        let (id, node) = cycle.nodes.iter_mut().enumerate().find(|(_, node)| matches!(node, ValueNode::Datatype { fields, .. } if !fields.is_empty())).unwrap();
        let ValueNode::Datatype { fields, .. } = node else {
            unreachable!()
        };
        fields[0] = id;
        assert!(cycle
            .check_export_shape(&input)
            .unwrap_err()
            .contains("topological"));
        let mut malformed = flat.clone();
        malformed.functions[0].default = boolean;
        assert!(malformed
            .check_export_shape(&input)
            .unwrap_err()
            .contains("function default sort"));
        let mut selector = flat;
        selector.selectors[0].rows[0].1 = boolean;
        assert!(selector
            .check_export_shape(&input)
            .unwrap_err()
            .contains("selector result sort"));
    }

    #[test]
    fn model_budget_and_cancellation_return_no_export() {
        let control = Rc::new(CheckControl::new(&CheckLimits::default()));
        let mut prepared = super::super::encode::prepare_solver(
            "(set-logic QF_DT)(declare-datatype N ((z)(s (p N))))(declare-const x N)(check-sat)",
            control.clone(),
            usize::MAX,
        )
        .unwrap();
        assert_eq!(
            prepared.solver.solve(&[], &mut || control.poll().is_err()),
            SolveResult::Sat
        );
        let snapshot = prepared
            .solver
            .theory()
            .datatype()
            .model_snapshot()
            .unwrap();
        assert!(build_with_control(&prepared.input, snapshot, &control, 0)
            .unwrap_err()
            .contains("node bound"));
        let token = CancellationToken::new();
        token.cancel();
        let cancelled = CheckControl::new(&CheckLimits {
            timeout: None,
            cancellation: Some(token),
        });
        assert!(
            build_with_control(&prepared.input, snapshot, &cancelled, usize::MAX)
                .unwrap_err()
                .contains("stopped")
        );
        assert!(build_with_control(&prepared.input, snapshot, &control, usize::MAX).is_ok());
    }
}
