use crate::engine::{
    euf::NodeId,
    lit::Lit,
    sat::certificate::UnplacedSink,
    theory::hub::{Combined, TheoryHub},
};
use std::{
    cell::{Cell, RefCell},
    collections::{BTreeMap, BTreeSet},
    rc::Rc,
};
type Search = Solver<TheoryHub<Combined>, UnplacedSink>;
use super::super::plugin::ENodeRole;
use super::problem::{encode_boolean_problem_checked, InputAtom, Problem};
use crate::check_control::CheckControl;
use crate::engine::euf::FuncId;
use crate::engine::ir::AtomKind;
use crate::engine::lra::atoms::{Expression, Relation};
use crate::engine::sat::{SolveResult, Solver};
use crate::exact::ExactRational;

#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub(crate) enum Domain {
    Integer,
    Real,
}

#[derive(Clone)]
pub(crate) struct Interface {
    pub(crate) sort: Domain,
    pub(crate) column: u32,
    pub(crate) function: u32,
    pub(crate) arguments: Vec<usize>,
}

pub(crate) struct Predicate {
    pub(crate) function: u32,
    pub(crate) arguments: Vec<usize>,
    pub(crate) truth_atom: usize,
}

pub(crate) struct Suggestions {
    pub(super) pause: Rc<Cell<bool>>,
    pub(super) point: Rc<RefCell<Option<crate::engine::lra::atoms::solver::Model>>>,
}

pub(crate) struct Run {
    pub(crate) answer: SolveResult,
    pub(crate) values: Vec<ExactRational>,
    pub(crate) congruences: Vec<(usize, usize)>,
    pub(crate) detail: String,
}

pub(crate) fn run(
    problem: Problem,
    interfaces: &[Interface],
    integers: &BTreeSet<u32>,
    control: Rc<CheckControl>,
) -> Result<Run, String> {
    run_with_predicates(problem, interfaces, &[], integers, control)
}

pub(crate) fn run_with_predicates(
    problem: Problem,
    interfaces: &[Interface],
    predicates: &[Predicate],
    integers: &BTreeSet<u32>,
    control: Rc<CheckControl>,
) -> Result<Run, String> {
    validate_interfaces(&problem, interfaces, predicates, integers, &control)?;
    let (mut input, mut source_context) =
        super::integer_join::input_with_context(&problem, &control, false, usize::MAX)
            .map_err(|_| "hub input failed".to_owned())?;
    configure_input(&mut input, integers)?;
    run_prepared(
        problem,
        interfaces,
        predicates,
        integers,
        control,
        input,
        &mut source_context,
    )
}

pub(crate) struct Preparation {
    integer: Option<super::integer_join::IntegerPreparation>,
}

impl Preparation {
    pub(crate) fn new() -> Self {
        Self { integer: None }
    }
}

pub(crate) fn run_reusing(
    problem: Problem,
    interfaces: &[Interface],
    integers: &BTreeSet<u32>,
    control: Rc<CheckControl>,
    preparation: &mut Preparation,
) -> Result<Run, String> {
    let mut integer = preparation
        .integer
        .take()
        .unwrap_or_else(super::integer_join::IntegerPreparation::new);
    validate_interfaces(&problem, interfaces, &[], integers, &control)?;
    let (mut prepared, mut input) = integer
        .prepare_real(&problem, &control, usize::MAX)
        .map_err(|_| "hub input failed".to_owned())?;
    configure_input(&mut input, integers)?;
    let result = run_prepared(
        problem,
        interfaces,
        &[],
        integers,
        control,
        input.clone(),
        prepared.context_mut(),
    );
    if result
        .as_ref()
        .is_ok_and(|run| run.answer != SolveResult::Unknown)
    {
        integer.retain(prepared, input);
        preparation.integer = Some(integer);
    }
    result
}

fn validate_interfaces(
    problem: &Problem,
    interfaces: &[Interface],
    predicates: &[Predicate],
    integers: &BTreeSet<u32>,
    control: &CheckControl,
) -> Result<(), String> {
    for (index, interface) in interfaces.iter().enumerate() {
        control.poll().map_err(|e| format!("{e:?}"))?;
        if interface.column >= problem.variables || interface.arguments.iter().any(|&a| a >= index)
        {
            return Err("invalid arithmetic interface".into());
        }
        if (interface.sort == Domain::Integer) != integers.contains(&interface.column) {
            return Err("interface integrality differs from its column".into());
        }
    }
    for predicate in predicates {
        control.poll().map_err(|e| format!("{e:?}"))?;
        if predicate.truth_atom >= problem.atoms.len()
            || predicate.arguments.iter().any(|&a| a >= interfaces.len())
            || interfaces
                .iter()
                .any(|term| term.function == predicate.function)
        {
            return Err("invalid Boolean predicate interface".into());
        }
    }
    Ok(())
}

fn configure_input(input: &mut Rc<super::Input>, integers: &BTreeSet<u32>) -> Result<(), String> {
    let prepared = Rc::get_mut(input).ok_or("shared combination input")?;
    prepared.terms.clear();
    prepared.integer_vars = integers.clone();
    prepared.lazy_disequalities = true;
    prepared.branch_budget = usize::MAX;
    Ok(())
}

fn run_prepared(
    problem: Problem,
    interfaces: &[Interface],
    predicates: &[Predicate],
    integers: &BTreeSet<u32>,
    control: Rc<CheckControl>,
    input: Rc<super::Input>,
    source_context: &mut crate::term::Context,
) -> Result<Run, String> {
    let integer = !integers.is_empty();
    fn bad(e: impl std::fmt::Debug) -> String {
        format!("hub setup: {e:?}")
    }
    let mut context = crate::term::Context::new();
    let integer_sort = context.fresh_sort("Integer").map_err(bad)?;
    let mut hub = super::runtime::controlled_hub(input.clone(), control.clone(), usize::MAX)
        .map_err(|e| format!("{e:?}"))?;
    let plugin = hub.arithmetic_mut(super::ARITHMETIC);
    plugin.dynamic_atoms = true;
    plugin.propagation = None;
    plugin.model_phases = false;
    let mut nodes = Vec::new();
    for interface in interfaces {
        control.poll().map_err(|e| format!("{e:?}"))?;
        let args = interface
            .arguments
            .iter()
            .map(|&i| nodes[i])
            .collect::<Vec<_>>();
        let node = hub
            .intern_term(
                input.variables[interface.column as usize],
                if interface.sort == Domain::Integer {
                    integer_sort
                } else {
                    input.real
                },
                ENodeRole::Shared,
                FuncId(interface.function),
                &args,
            )
            .map_err(bad)?;
        nodes.push(node);
    }
    let mut predicate_atoms = Vec::with_capacity(predicates.len());
    for (index, predicate) in predicates.iter().enumerate() {
        control.poll().map_err(|e| format!("{e:?}"))?;
        let declaration = source_context
            .declare(format!("predicate{index}"), &[], input.boolean)
            .map_err(bad)?;
        let (source, atom) = {
            let mut arena = input.arena.borrow_mut();
            let source = arena
                .intern_application(declaration, &[], input.boolean, &[])
                .map_err(bad)?;
            let atom = arena.intern_boolean_atom(source).map_err(bad)?;
            (source, atom)
        };
        let arguments = predicate
            .arguments
            .iter()
            .map(|&i| nodes[i])
            .collect::<Vec<_>>();
        let node = hub
            .intern_term(
                source,
                input.boolean,
                ENodeRole::Shared,
                FuncId(predicate.function),
                &arguments,
            )
            .map_err(bad)?;
        predicate_atoms.push((atom, source, node, predicate.truth_atom));
    }
    let pause = Rc::new(Cell::new(false));
    hub.enable_combination(&nodes, pause.clone());
    let suggested = Rc::new(std::cell::RefCell::new(None));
    hub.arithmetic_mut(super::ARITHMETIC).model_suggestions = Some(Suggestions {
        pause: pause.clone(),
        point: suggested.clone(),
    });
    let plugin = hub.arithmetic(super::ARITHMETIC);
    let count = plugin.solver.table().atom_count();
    let atoms = input
        .atoms
        .iter()
        .map(|(atom, _)| plugin.physical(plugin.prepared[atom]))
        .collect::<Vec<_>>();
    let mut solver =
        Solver::new_with_certificate(hub, crate::engine::sat::certificate::UnplacedSink);
    initialize_variables(&mut solver, count)?;
    let guard = solver.new_var().pos();
    solver.add_clause(&[guard]);
    for (atom, source, node, truth) in predicate_atoms {
        control.poll().map_err(|e| format!("{e:?}"))?;
        let variable = solver.new_var();
        solver.set_theory_var(variable);
        let predicate = variable.pos();
        solver
            .theory_mut()
            .register_boolean_atom(atom, AtomKind::Boolean(source), predicate, node)
            .map_err(bad)?;
        // Distinct owners retain their atoms; these clauses share only the predicate truth.
        solver.add_clause(&[!predicate, atoms[truth]]);
        solver.add_clause(&[predicate, !atoms[truth]]);
    }
    encode_boolean_problem_checked(&problem, &atoms, &mut solver, |_, _| control.poll())
        .map_err(|e| format!("{e:?}"))?;
    let index: BTreeMap<NodeId, usize> = nodes
        .iter()
        .copied()
        .enumerate()
        .map(|(i, n)| (n, i))
        .collect();
    let arrangement = Arrangement {
        input: &input,
        interfaces,
        nodes: &nodes,
        variables: problem.variables,
        integer,
        control: &control,
    };
    let mut registered = BTreeMap::<(usize, usize), Lit>::new();
    let mut rounds = 0;
    let mut merge_clauses = 0;
    let mut model_splits = 0;
    let columns: BTreeMap<_, _> = interfaces
        .iter()
        .enumerate()
        .map(|(i, t)| (t.column, i))
        .collect();
    for source in &problem.atoms {
        if !matches!(source.relation, Relation::Equal | Relation::Distinct) {
            continue;
        }
        let direct = |e: &Expression| {
            if e.constant == super::rational(0)
                && e.terms.len() == 1
                && e.terms[0].1 == super::rational(1)
            {
                columns.get(&e.terms[0].0).copied()
            } else {
                None
            }
        };
        if let (Some(i), Some(j)) = (direct(&source.left), direct(&source.right)) {
            if i != j {
                let (i, j) = (i.min(j), i.max(j));
                if let std::collections::btree_map::Entry::Vacant(entry) = registered.entry((i, j))
                {
                    entry.insert(arrangement.pair(&mut solver, i, j)?);
                }
            }
        }
    }
    let (raw, values) = loop {
        rounds += 1;
        let raw = solver.solve(&[], &mut || control.poll().is_err() || pause.get());
        let pending = solver.theory_mut().take_combination();
        let proposal: Option<crate::engine::lra::atoms::solver::Model> =
            suggested.borrow_mut().take();
        if proposal.is_some() && raw == SolveResult::Sat {
            return Err("deferred integer feasibility returned SAT".into());
        }
        if control.poll().is_err() {
            break (SolveResult::Unknown, Vec::new());
        }
        let mut wanted = BTreeMap::<(usize, usize), Vec<Vec<Lit>>>::new();
        for (a, b, premises) in pending {
            let i = index[&a];
            let j = index[&b];
            if i != j {
                wanted
                    .entry((i.min(j), i.max(j)))
                    .or_default()
                    .push(premises);
            }
        }
        let mut point = Vec::new();
        if raw == SolveResult::Sat || proposal.is_some() {
            point = match proposal.as_ref() {
                Some(p) => p.values.clone(),
                None => {
                    solver
                        .theory()
                        .arithmetic(super::ARITHMETIC)
                        .point()
                        .map_err(|e| format!("point {e:?}"))?
                        .values
                }
            };
            let mut groups = BTreeMap::<(Domain, ExactRational), Vec<usize>>::new();
            for (i, it) in interfaces.iter().enumerate() {
                groups
                    .entry((it.sort, point[it.column as usize].clone()))
                    .or_default()
                    .push(i);
            }
            for group in groups.values() {
                let mut roots = BTreeMap::new();
                for &i in group {
                    roots
                        .entry(solver.theory().combination_root(nodes[i]))
                        .or_insert(i);
                }
                let reps = roots.values().copied().collect::<Vec<_>>();
                if let Some(&first) = reps.first() {
                    for &other in &reps[1..] {
                        let key = (first.min(other), first.max(other));
                        if !registered.contains_key(&key) {
                            wanted.entry(key).or_default();
                            model_splits += 1;
                        }
                    }
                }
            }
        }
        if wanted.is_empty() {
            if proposal.is_some() {
                continue;
            }
            break (raw, point);
        }
        solver.add_clause(&[guard]);
        for ((i, j), premises) in wanted {
            control.poll().map_err(|e| format!("{e:?}"))?;
            let lit = if let Some(&lit) = registered.get(&(i, j)) {
                lit
            } else {
                let lit = arrangement.pair(&mut solver, i, j)?;
                registered.insert((i, j), lit);
                lit
            };
            for reason in premises {
                let mut clause = vec![lit];
                clause.extend(reason.into_iter().map(|p| !p));
                solver.add_clause(&clause);
                merge_clauses += 1;
            }
        }
    };
    let plugin = solver.theory().arithmetic(super::ARITHMETIC);
    let info=format!("hub\traw={raw:?}\tsat_conflicts={}\tpivots={}\tchecks={}\tsplits={}\tinterfaces={}\tunknown={:?}\tcombination_rounds={rounds}\tpairs={}\tmerge_clauses={merge_clauses}\tmodel_splits={model_splits}",solver.stats().conflicts,plugin.cost.pivots,plugin.cost.checks,plugin.cost.splits,interfaces.len(),solver.unknown_reason(),registered.len());
    let mut congruences = solver
        .theory()
        .combination_congruences()
        .into_iter()
        .filter_map(|(a, b)| Some((*index.get(&a)?, *index.get(&b)?)))
        .filter(|&(a, b)| {
            interfaces[a].function == interfaces[b].function && !interfaces[a].arguments.is_empty()
        })
        .collect::<Vec<_>>();
    congruences.sort_unstable();
    congruences.dedup();
    Ok(Run {
        answer: raw,
        values,
        congruences,
        detail: info,
    })
}

fn atom(
    solver: &mut Search,
    atom: &InputAtom,
    variables: u32,
    integer: bool,
    control: &CheckControl,
) -> Result<Lit, String> {
    let plugin = solver.theory_mut().arithmetic_mut(super::ARITHMETIC);
    let normalized = if integer {
        Some(
            super::super::lia::normalize_all_integer_atom_controlled(
                &atom.left,
                atom.relation,
                &atom.right,
                variables,
                &plugin.input.integer_vars,
                control,
            )
            .map_err(|e| format!("normalize {e:?}"))?,
        )
    } else {
        None
    };
    let (left, relation, right) = match normalized.as_ref() {
        Some(super::super::lia::IntegerAtom::Mixed) | None => {
            (atom.left.clone(), atom.relation, atom.right.clone())
        }
        Some(record) => super::super::lia::atom_solver_form(record),
    };
    let local = plugin
        .solver
        .intern_root(&left, relation, &right)
        .map_err(|e| format!("intern {e:?}"))?;
    if let Some(record) = normalized.as_ref() {
        if !matches!(record, super::super::lia::IntegerAtom::Mixed) {
            plugin.intern_recorded(record);
        }
    }
    if plugin.physical.contains_key(&local.atom()) {
        return Ok(plugin.physical(local));
    }
    let id = plugin.new_atom_id();
    let kind = plugin.synthetic_kind;
    let var = solver.new_var();
    solver.set_theory_var(var);
    let physical = var.lit(!local.positive());
    let hub = solver.theory_mut();
    hub.arithmetic_mut(super::ARITHMETIC)
        .prepared
        .insert(id, local);
    hub.claim_atom(id, kind, physical, super::ARITHMETIC)
        .map_err(|e| format!("claim {e:?}"))?;
    hub.internalize_atom(super::ARITHMETIC, id)
        .map_err(|e| format!("internalize {e:?}"))?;
    Ok(physical)
}

struct Arrangement<'a> {
    input: &'a super::Input,
    interfaces: &'a [Interface],
    nodes: &'a [NodeId],
    variables: u32,
    integer: bool,
    control: &'a CheckControl,
}
impl Arrangement<'_> {
    fn pair(&self, solver: &mut Search, i: usize, j: usize) -> Result<Lit, String> {
        self.control.poll().map_err(|e| format!("{e:?}"))?;
        let Self {
            input,
            interfaces,
            nodes,
            variables,
            integer,
            control,
        } = self;
        if interfaces[i].sort != interfaces[j].sort {
            return Err("different interface sorts".into());
        }
        let expr = |column| Expression {
            terms: vec![(column, super::rational(1))],
            constant: super::rational(0),
        };
        let arith = atom(
            solver,
            &InputAtom {
                left: expr(interfaces[i].column),
                relation: Relation::Equal,
                right: expr(interfaces[j].column),
            },
            *variables,
            *integer,
            control,
        )?;
        let left = input.variables[interfaces[i].column as usize];
        let right = input.variables[interfaces[j].column as usize];
        let source = input
            .arena
            .borrow_mut()
            .intern_ground(crate::term::Operator::Equal, input.boolean, &[left, right])
            .map_err(|e| format!("{e:?}"))?;
        let id = input
            .arena
            .borrow_mut()
            .intern_boolean_atom(source)
            .map_err(|e| format!("{e:?}"))?;
        let v = solver.new_var();
        solver.set_theory_var(v);
        solver.set_phase(v, true);
        let lit = v.pos();
        solver
            .theory_mut()
            .register_equality_atom(id, AtomKind::Boolean(source), lit, nodes[i], nodes[j])
            .map_err(|e| format!("hub setup {e:?}"))?;
        solver.theory_mut().combination_known(nodes[i], nodes[j]);
        solver.add_clause(&[!lit, arith]);
        solver.add_clause(&[lit, !arith]);
        Ok(lit)
    }
}

fn initialize_variables(solver: &mut Search, count: usize) -> Result<(), String> {
    for index in 0..count {
        let variable = solver.new_var();
        if variable.0 != u32::try_from(index).map_err(|_| "SAT variable capacity")? {
            return Err("native SAT variable order".into());
        }
        solver.set_theory_var(variable);
    }
    Ok(())
}

#[cfg(test)]
#[path = "combination_tests.rs"]
mod tests;

#[cfg(test)]
#[path = "combination_reuse_tests.rs"]
mod reuse_tests;
