use super::super::problem::InputAtom;
use super::*;
use crate::engine::hash::FxHashMap;
use crate::engine::ir::{AtomId, AtomKind};

struct AtomPreparation {
    source: InputAtom,
    node: IrId,
    atom: (AtomId, AtomKind),
    companions: Vec<(AtomId, AtomKind)>,
}

fn same_expression(
    previous: &Expression,
    current: &Expression,
    control: &CheckControl,
) -> Result<bool, BuildFailure> {
    if previous.constant != current.constant || previous.terms.len() != current.terms.len() {
        return Ok(false);
    }
    for (old, new) in previous.terms.iter().zip(&current.terms) {
        control.poll()?;
        if old != new {
            return Ok(false);
        }
    }
    Ok(true)
}

impl AtomPreparation {
    fn matches(&self, source: &InputAtom, control: &CheckControl) -> Result<bool, BuildFailure> {
        Ok(self.source.relation == source.relation
            && same_expression(&self.source.left, &source.left, control)?
            && same_expression(&self.source.right, &source.right, control)?)
    }
}

pub(crate) struct IntegerPreparation {
    prepared: Option<ArenaPreparation>,
}

impl IntegerPreparation {
    pub(crate) fn new() -> Self {
        Self { prepared: None }
    }

    #[cfg(test)]
    pub(crate) fn epoch_for_test(&self) -> Option<u64> {
        Some(self.prepared.as_ref()?.arena.as_ref()?.epoch())
    }

    pub(crate) fn check(
        &mut self,
        problem: &Problem,
        control: Rc<CheckControl>,
        branches: usize,
        pivots: usize,
        default: bool,
    ) -> JoinRun {
        let prepared = self.prepare(problem, &control, branches);
        let (prepared, mut input) = match prepared {
            Ok(prepared) => prepared,
            Err(error) => return failed_run(error),
        };
        let run = if default {
            match super::integer_join_default::run_prepared_with_model_probe(
                problem, &control, &mut input, pivots,
            ) {
                Ok(run) => run,
                Err(error) => failed_run(error),
            }
        } else {
            super::integer_join_checked::check_prepared(problem, control, input.clone(), pivots)
        };
        if !matches!(run.answer, JoinAnswer::Stopped(_) | JoinAnswer::Defect(_)) {
            self.retain(prepared, input);
        }
        run
    }

    pub(super) fn prepare(
        &mut self,
        problem: &Problem,
        control: &CheckControl,
        branches: usize,
    ) -> Result<(ArenaPreparation, Rc<Input>), BuildFailure> {
        self.prepare_mode(problem, control, true, branches)
    }

    pub(in crate::engine::theory::lra) fn prepare_real(
        &mut self,
        problem: &Problem,
        control: &CheckControl,
        branches: usize,
    ) -> Result<(ArenaPreparation, Rc<Input>), BuildFailure> {
        self.prepare_mode(problem, control, false, branches)
    }

    fn prepare_mode(
        &mut self,
        problem: &Problem,
        control: &CheckControl,
        integer: bool,
        branches: usize,
    ) -> Result<(ArenaPreparation, Rc<Input>), BuildFailure> {
        let retained = self.prepared.take();
        control.poll()?;
        let mut prepared = match retained {
            Some(prepared) => prepared,
            None => ArenaPreparation::new()?,
        };
        let input = prepared.prepare(problem, control, integer, branches)?;
        Ok((prepared, input))
    }

    pub(in crate::engine::theory::lra) fn retain(
        &mut self,
        mut prepared: ArenaPreparation,
        input: Rc<Input>,
    ) {
        let Ok(input) = Rc::try_unwrap(input) else {
            return;
        };
        let arena = input.arena.into_inner();
        // A completed query can retain at most one equally sized unreachable prefix.
        if arena.len() > prepared.live_nodes.saturating_mul(2) {
            return;
        }
        prepared.arena = Some(arena);
        prepared.forms = input.forms;
        if prepared.variables.is_empty() {
            prepared.variables = input.variables;
        }
        self.prepared = Some(prepared);
    }
}

fn failed_run(error: BuildFailure) -> JoinRun {
    JoinRun {
        answer: failure(error),
        raw: SolveResult::Unknown,
        costs: [0; 4],
        budget: None,
    }
}

pub(in crate::engine::theory::lra) struct ArenaPreparation {
    context: Context,
    arena: Option<IrArena>,
    real: Sort,
    boolean: Sort,
    variables: Vec<IrId>,
    forms: FxHashMap<IrId, super::super::Form>,
    live_nodes: usize,
    atom_prefix: Vec<AtomPreparation>,
}

impl ArenaPreparation {
    pub(in crate::engine::theory::lra) fn context_mut(&mut self) -> &mut Context {
        &mut self.context
    }

    pub(super) fn into_context(self) -> Context {
        self.context
    }

    pub(super) fn new() -> Result<Self, BuildFailure> {
        let mut context = Context::new();
        let boolean = context.bool_sort();
        let mut arena = IrArena::try_new(boolean).map_err(defect)?;
        let real = arena.intern_real_sort(&mut context).map_err(defect)?;
        Ok(Self {
            context,
            arena: Some(arena),
            real,
            boolean,
            variables: Vec::new(),
            forms: FxHashMap::default(),
            live_nodes: 0,
            atom_prefix: Vec::new(),
        })
    }

    pub(super) fn prepare(
        &mut self,
        problem: &Problem,
        control: &CheckControl,
        integer: bool,
        branch_budget: usize,
    ) -> Result<Rc<Input>, BuildFailure> {
        validate(problem, control)?;
        let mut arena = self
            .arena
            .take()
            .ok_or_else(|| defect("missing arithmetic arena"))?;
        let real = self.real;
        let boolean = self.boolean;
        let count = usize::try_from(problem.variables).map_err(defect)?;
        while self.variables.len() < count {
            control.poll()?;
            let index = self.variables.len();
            let declaration = self
                .context
                .declare(format!("x{index}"), &[], real)
                .map_err(defect)?;
            self.variables.push(
                arena
                    .intern_real_variable(&self.context, declaration)
                    .map_err(defect)?,
            );
        }
        let variables = if count == self.variables.len() {
            std::mem::take(&mut self.variables)
        } else {
            self.variables[..count].to_vec()
        };
        let terms = variables.clone();
        let mut atoms = Vec::new();
        let mut atom_nodes = Vec::new();
        let mut fresh = Vec::new();
        for (index, atom) in problem.atoms.iter().enumerate() {
            control.poll()?;
            if let Some(previous) = self.atom_prefix.get(index) {
                if previous.matches(atom, control)? {
                    atoms.push(previous.atom);
                    atom_nodes.push(previous.node);
                    fresh.extend_from_slice(&previous.companions);
                    continue;
                }
            }
            self.atom_prefix.truncate(index);
            let left = expression(&mut arena, real, &variables, &atom.left, control)?;
            let right = expression(&mut arena, real, &variables, &atom.right, control)?;
            let node = comparison(&mut arena, left, atom.relation, right)?;
            let id = if atom.relation == Relation::Equal {
                arena.intern_equality_atom(left, right).map_err(defect)?
            } else {
                arena.intern_boolean_atom(node).map_err(defect)?
            };
            let kind = arena.atom(id).map_err(defect)?;
            atoms.push((id, kind));
            atom_nodes.push(node);
            let companions = fresh.len();
            if matches!(atom.relation, Relation::Equal | Relation::Distinct) {
                // The companions read the sides in the atom's own order: the arena orders an
                // equality's sides, and the checked lane finds each companion's source among the
                // splits of the atoms as interned.
                let (left, right) = match kind {
                    crate::engine::ir::AtomKind::Equality(first, second) => (first, second),
                    crate::engine::ir::AtomKind::Boolean(_) => (left, right),
                };
                for relation in [Relation::Less, Relation::Greater] {
                    control.poll()?;
                    let node = comparison(&mut arena, left, relation, right)?;
                    let id = arena.intern_boolean_atom(node).map_err(defect)?;
                    fresh.push((id, arena.atom(id).map_err(defect)?));
                }
            }
            self.atom_prefix.push(AtomPreparation {
                source: atom.clone(),
                node,
                atom: (id, kind),
                companions: fresh[companions..].to_vec(),
            });
        }
        self.atom_prefix.truncate(problem.atoms.len());
        let mut boolean_nodes = Vec::new();
        for node in &problem.nodes {
            control.poll()?;
            let node = match *node {
                Node::Atom(atom) => atom_nodes[atom],
                Node::Not(a) => arena
                    .intern_ground(Operator::Not, boolean, &[boolean_nodes[a]])
                    .map_err(defect)?,
                Node::And(a, b) => arena
                    .intern_ground(
                        Operator::And,
                        boolean,
                        &[boolean_nodes[a], boolean_nodes[b]],
                    )
                    .map_err(defect)?,
                Node::Or(a, b) => arena
                    .intern_ground(Operator::Or, boolean, &[boolean_nodes[a], boolean_nodes[b]])
                    .map_err(defect)?,
                Node::Implies(a, b) => arena
                    .intern_ground(
                        Operator::Implies,
                        boolean,
                        &[boolean_nodes[a], boolean_nodes[b]],
                    )
                    .map_err(defect)?,
                Node::Xor(a, b) => arena
                    .intern_ground(
                        Operator::Xor,
                        boolean,
                        &[boolean_nodes[a], boolean_nodes[b]],
                    )
                    .map_err(defect)?,
            };
            boolean_nodes.push(node);
        }
        let mut roots = Vec::new();
        for root in &problem.assertions {
            control.poll()?;
            roots.push(boolean_nodes[*root]);
        }
        for node in terms.iter().chain(&atom_nodes) {
            control.poll()?;
            roots.push(*node);
        }
        for &(_, kind) in &fresh {
            control.poll()?;
            let crate::engine::ir::AtomKind::Boolean(node) = kind else {
                return Err(defect("strict Boolean atom"));
            };
            roots.push(node);
        }
        control.poll()?;
        let frozen = arena.freeze_real_problem(&roots).map_err(defect)?;
        frozen.check_arena(&arena).map_err(defect)?;
        control.poll()?;
        let mut wanted = terms.clone();
        for &(_, kind) in atoms.iter().chain(&fresh) {
            match kind {
                crate::engine::ir::AtomKind::Boolean(node) => wanted.push(node),
                crate::engine::ir::AtomKind::Equality(left, right) => wanted.extend([left, right]),
            }
        }
        let missing: Vec<_> = wanted
            .into_iter()
            .filter(|node| !self.forms.contains_key(node))
            .collect();
        if !missing.is_empty() {
            self.forms.extend(super::super::problem_forms(
                &frozen, real, &variables, &missing,
            ));
        }
        self.live_nodes = frozen.nodes().len();
        let forms = std::mem::take(&mut self.forms);
        control.poll()?;
        let mut input = Input::pure_real(
            RefCell::new(arena),
            real,
            boolean,
            variables,
            terms,
            forms,
            atoms,
            fresh,
            boolean_nodes,
        );
        if integer {
            for variable in 0..problem.variables {
                control.poll()?;
                input.integer_vars.insert(variable);
            }
            input.branch_budget = branch_budget;
        }
        control.poll()?;
        Ok(Rc::new(input))
    }
}

#[cfg(test)]
#[path = "integer_join_preparation_tests.rs"]
mod tests;
