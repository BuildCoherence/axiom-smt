use std::sync::Arc;

use crate::check_control::CheckControl;
use crate::query::QuerySnapshot;
use crate::term::{Declaration, Operator};

use super::super::artifact::{
    AnswerArtifactId, ArtifactError, ArtifactId, ArtifactMeta, PassDiscipline, ProvenanceSet,
    ValidityContext,
};
use super::super::euf::{FuncId, NodeId};
use super::super::hash::FxHashMap;
use super::super::ir::{AtomId, AtomKind, IrId};
use super::super::lit::{Lit, Var};
use super::super::sat::{SolveResult, Solver};
use super::super::theory::{ENodeRole, PluginId, TheoryHub, UfOnly};
use super::base::{BaseError, BaseLit, BaseVariable, WorkerBase};

#[derive(Debug)]
pub(crate) enum WorkerError {
    Base(BaseError),
    HubBinding,
    Artifact(ArtifactError),
    InvalidAllocation,
    InvalidRecipe,
    ForeignWorker,
    UnmappedPrivateLiteral,
    UnpublishableLiteral,
}

impl From<BaseError> for WorkerError {
    fn from(error: BaseError) -> Self {
        Self::Base(error)
    }
}
impl From<ArtifactError> for WorkerError {
    fn from(error: ArtifactError) -> Self {
        Self::Artifact(error)
    }
}

#[derive(Clone, Debug)]
pub(crate) struct WorkerLiteral {
    worker: Arc<()>,
    literal: Lit,
}

impl WorkerLiteral {
    pub(crate) fn literal(&self) -> Lit {
        self.literal
    }
}

#[derive(Clone)]
pub(crate) struct SharedLiteral {
    base: Arc<WorkerBase>,
    atom: AtomId,
    negated: bool,
}

pub(crate) struct WorkerInstance {
    base: Arc<WorkerBase>,
    identity: Arc<()>,
    solver: Solver<TheoryHub<UfOnly>>,
    base_to_local: Vec<Var>,
    local_to_base: Vec<Option<usize>>,
    assumptions: Vec<Lit>,
}

impl WorkerInstance {
    pub(crate) fn new(
        base: Arc<WorkerBase>,
        snapshot: &QuerySnapshot,
        control: &CheckControl,
    ) -> Result<Self, WorkerError> {
        let order: Vec<_> = (0..base.variables().len()).collect();
        Self::materialize(base, snapshot, control, &order, 0)
    }

    fn materialize(
        base: Arc<WorkerBase>,
        snapshot: &QuerySnapshot,
        control: &CheckControl,
        order: &[usize],
        padding: usize,
    ) -> Result<Self, WorkerError> {
        base.validate_for(snapshot)?;
        control.poll().map_err(BaseError::Stopped)?;
        let count = base.variables().len();
        if order.len() != count {
            return Err(WorkerError::InvalidAllocation);
        }
        let mut seen = vec![false; count];
        for &index in order {
            let slot = seen.get_mut(index).ok_or(WorkerError::InvalidAllocation)?;
            if std::mem::replace(slot, true) {
                return Err(WorkerError::InvalidAllocation);
            }
        }
        let mut solver = Solver::new(TheoryHub::new_uf_only());
        let mut base_to_local = vec![Var(0); count];
        let mut local_to_base = Vec::with_capacity(count + padding);
        for _ in 0..padding {
            solver.new_var();
            local_to_base.push(None);
        }
        for &index in order {
            base_to_local[index] = solver.new_var();
            local_to_base.push(Some(index));
        }
        let mut worker = Self {
            base,
            identity: Arc::new(()),
            solver,
            base_to_local,
            local_to_base,
            assumptions: Vec::new(),
        };
        worker.replay_terms(control)?;
        worker.replay_clauses(snapshot, control)?;
        worker.assumptions = worker
            .base
            .assumptions()
            .iter()
            .map(|&lit| worker.lower(lit))
            .collect();
        Ok(worker)
    }

    fn lower(&self, literal: BaseLit) -> Lit {
        self.base_to_local[literal.variable.index()].lit(literal.negative)
    }

    fn replay_terms(&mut self, control: &CheckControl) -> Result<(), WorkerError> {
        let mut nodes = FxHashMap::<IrId, NodeId>::default();
        let mut functions = FxHashMap::<Declaration, FuncId>::default();
        let mut next_func = 0;
        let boolean_atoms: FxHashMap<_, _> = self
            .base
            .atoms()
            .iter()
            .filter_map(|atom| match atom.kind {
                AtomKind::Boolean(term) => Some((term, atom.literal)),
                AtomKind::Equality(..) => None,
            })
            .collect();
        let term_literals: FxHashMap<_, _> = self
            .base
            .terms()
            .iter()
            .map(|term| (term.id, term.literal))
            .collect();
        let mut boolean_nodes = FxHashMap::<BaseLit, NodeId>::default();
        let hub = self.solver.theory_mut();
        for term in self.base.terms() {
            control.poll().map_err(BaseError::Stopped)?;
            if !term.shared {
                continue;
            }
            let constant_value = |literal: BaseLit| {
                (self.base.variables()[literal.variable.index()] == BaseVariable::Constant)
                    .then_some(!literal.negative)
            };
            let binding = boolean_atoms.get(&term.id).copied().or(term.literal);
            let node = match term.operator {
                Operator::Apply(declaration) => {
                    let func = *functions.entry(declaration).or_insert_with(|| {
                        let func = FuncId(next_func);
                        next_func += 1;
                        func
                    });
                    let args = term
                        .arguments
                        .iter()
                        .map(|id| nodes.get(id).copied().ok_or(WorkerError::InvalidRecipe))
                        .collect::<Result<Vec<_>, _>>()?;
                    hub.intern_term(term.id, term.sort, ENodeRole::Uf, func, &args)
                        .map_err(|_| WorkerError::HubBinding)?
                }
                Operator::Ite if term.sort != self.base.snapshot().bool_sort() => {
                    let condition = term_literals
                        .get(&term.arguments[0])
                        .copied()
                        .flatten()
                        .and_then(constant_value);
                    let left = *nodes
                        .get(&term.arguments[1])
                        .ok_or(WorkerError::InvalidRecipe)?;
                    let right = *nodes
                        .get(&term.arguments[2])
                        .ok_or(WorkerError::InvalidRecipe)?;
                    if let Some(condition) = condition {
                        hub.bind_existing_term(
                            term.id,
                            term.sort,
                            ENodeRole::Shared,
                            if condition { left } else { right },
                        )
                        .map_err(|_| WorkerError::HubBinding)?
                    } else if left == right {
                        hub.bind_existing_term(term.id, term.sort, ENodeRole::Shared, left)
                            .map_err(|_| WorkerError::HubBinding)?
                    } else {
                        let func = FuncId(next_func);
                        next_func += 1;
                        hub.intern_term(term.id, term.sort, ENodeRole::Shared, func, &[])
                            .map_err(|_| WorkerError::HubBinding)?
                    }
                }
                _ if term.sort == self.base.snapshot().bool_sort() => {
                    let literal = binding.ok_or(WorkerError::InvalidRecipe)?;
                    let alias = constant_value(literal)
                        .map(|value| {
                            if value {
                                hub.true_node()
                            } else {
                                hub.false_node()
                            }
                        })
                        .or_else(|| boolean_nodes.get(&literal).copied());
                    if let Some(node) = alias {
                        hub.bind_existing_term(term.id, term.sort, ENodeRole::Shared, node)
                            .map_err(|_| WorkerError::HubBinding)?
                    } else {
                        let func = FuncId(next_func);
                        next_func += 1;
                        hub.intern_term(term.id, term.sort, ENodeRole::Shared, func, &[])
                            .map_err(|_| WorkerError::HubBinding)?
                    }
                }
                _ => return Err(WorkerError::InvalidRecipe),
            };
            nodes.insert(term.id, node);
            if term.sort == self.base.snapshot().bool_sort() {
                if let Some(literal) = binding {
                    boolean_nodes.entry(literal).or_insert(node);
                }
            }
        }
        for atom in self.base.atoms() {
            control.poll().map_err(BaseError::Stopped)?;
            let literal =
                self.base_to_local[atom.literal.variable.index()].lit(atom.literal.negative);
            if self.base.variables()[atom.literal.variable.index()] == BaseVariable::Constant {
                self.solver
                    .theory_mut()
                    .claim_atom(atom.atom, atom.kind, literal, PluginId::EUF)
                    .map_err(|_| WorkerError::HubBinding)?;
                continue;
            }
            match atom.kind {
                AtomKind::Boolean(term) => {
                    if let Some(&node) = nodes.get(&term) {
                        self.solver
                            .theory_mut()
                            .register_boolean_atom(atom.atom, atom.kind, literal, node)
                            .map_err(|_| WorkerError::HubBinding)?;
                        self.solver.set_theory_var(literal.var());
                    } else {
                        self.solver
                            .theory_mut()
                            .claim_atom(atom.atom, atom.kind, literal, PluginId::EUF)
                            .map_err(|_| WorkerError::HubBinding)?;
                        self.solver.freeze_var(literal.var());
                    }
                }
                AtomKind::Equality(left, right) => {
                    let left = *nodes.get(&left).ok_or(WorkerError::InvalidRecipe)?;
                    let right = *nodes.get(&right).ok_or(WorkerError::InvalidRecipe)?;
                    let (left, right) = if left < right {
                        (left, right)
                    } else {
                        (right, left)
                    };
                    self.solver
                        .theory_mut()
                        .register_equality_atom(atom.atom, atom.kind, literal, left, right)
                        .map_err(|_| WorkerError::HubBinding)?;
                    self.solver.set_theory_var(literal.var());
                }
            }
        }
        Ok(())
    }

    fn replay_clauses(
        &mut self,
        snapshot: &QuerySnapshot,
        control: &CheckControl,
    ) -> Result<(), WorkerError> {
        let local = self.solver.admit_artifact(
            snapshot,
            ArtifactMeta::new(
                PassDiscipline::Local,
                ProvenanceSet::for_local_scaffolding(snapshot),
                ValidityContext::Local,
            )?,
        )?;
        let assumption = self.solver.admit_artifact(
            snapshot,
            ArtifactMeta::new(
                PassDiscipline::SingleQuery,
                ProvenanceSet::for_local_scaffolding(snapshot),
                ValidityContext::SingleQuery(self.base.dag().single_query_key()),
            )?,
        )?;
        self.solver.set_artifact_context(local, assumption)?;
        let mut artifacts = FxHashMap::<AnswerArtifactId, ArtifactId>::default();
        for clause in self.base.clauses() {
            control.poll().map_err(BaseError::Stopped)?;
            let artifact = if let Some(&id) = artifacts.get(&clause.artifact) {
                id
            } else {
                let metadata = self.base.artifacts().try_get(clause.artifact)?.clone();
                let id = self.solver.admit_artifact(snapshot, metadata)?;
                artifacts.insert(clause.artifact, id);
                id
            };
            let literals: Vec<_> = clause.literals.iter().map(|&lit| self.lower(lit)).collect();
            self.solver.add_clause_with_artifact(&literals, artifact)?;
        }
        self.solver.validate_artifacts(snapshot)?;
        Ok(())
    }

    pub(crate) fn atom_literal(
        &self,
        snapshot: &QuerySnapshot,
        atom: AtomId,
        negated: bool,
    ) -> Result<WorkerLiteral, WorkerError> {
        let literal = self.lower(self.base.atom_literal(snapshot, atom)?);
        Ok(WorkerLiteral {
            worker: self.identity.clone(),
            literal: if negated { !literal } else { literal },
        })
    }

    pub(crate) fn export_atom(
        &self,
        snapshot: &QuerySnapshot,
        literal: &WorkerLiteral,
        atom: AtomId,
    ) -> Result<SharedLiteral, WorkerError> {
        self.base.validate_for(snapshot)?;
        if !Arc::ptr_eq(&self.identity, &literal.worker) {
            return Err(WorkerError::ForeignWorker);
        }
        let index = self
            .local_to_base
            .get(literal.literal.var().index())
            .copied()
            .flatten()
            .ok_or(WorkerError::UnmappedPrivateLiteral)?;
        if self.base.variables()[index] != BaseVariable::SemanticAtom {
            return Err(WorkerError::UnpublishableLiteral);
        }
        let binding = self.base.atom_literal(snapshot, atom)?;
        if binding.variable.index() != index {
            return Err(BaseError::UnmappedAtom.into());
        }
        self.base.literal_atom(snapshot, binding, atom)?;
        Ok(SharedLiteral {
            base: self.base.clone(),
            atom,
            negated: literal.literal.is_negated() != binding.negative,
        })
    }

    pub(crate) fn import_atom(
        &self,
        snapshot: &QuerySnapshot,
        literal: &SharedLiteral,
    ) -> Result<WorkerLiteral, WorkerError> {
        self.base.validate_for(snapshot)?;
        if !WorkerBase::same_base(&self.base, &literal.base) {
            return Err(BaseError::IncompatibleCapture.into());
        }
        self.atom_literal(snapshot, literal.atom, literal.negated)
    }

    pub(crate) fn new_private_literal(&mut self) -> WorkerLiteral {
        let var = self.solver.new_var();
        self.local_to_base.push(None);
        WorkerLiteral {
            worker: self.identity.clone(),
            literal: var.pos(),
        }
    }

    pub(crate) fn solve(&mut self, control: &CheckControl) -> SolveResult {
        self.solver
            .solve(&self.assumptions, &mut || control.poll().is_err())
    }

    pub(crate) fn solver(&self) -> &Solver<TheoryHub<UfOnly>> {
        &self.solver
    }
}

#[cfg(test)]
mod tests {
    use super::super::base::tests::captures;
    use super::*;
    use crate::engine::encode::{build_worker_base, solve, EngineAnswer, EngineStats};
    use crate::engine::lit::LBool;
    use crate::engine::theory::TheoryValueKind;
    use crate::model_eval::validate_term_values;

    fn fixture(assertions: &str) -> Vec<(Arc<QuerySnapshot>, CheckControl)> {
        captures(&format!(
            "(declare-sort U 0)(declare-const a U)(declare-const b U)\
            (declare-fun f (U) U)(declare-fun h (Bool) Bool)\
            (declare-const p Bool)(declare-const q Bool)(declare-const r Bool){assertions}"
        ))
    }

    fn permuted(base: Arc<WorkerBase>, control: &CheckControl) -> WorkerInstance {
        let snapshot = base.snapshot().clone();
        let order: Vec<_> = (0..base.variables().len()).rev().collect();
        WorkerInstance::materialize(base, &snapshot, control, &order, 3).unwrap()
    }

    fn model_values(worker: &WorkerInstance) -> Vec<u32> {
        let mut values = Vec::new();
        let mut indices = FxHashMap::default();
        for term in worker.base.terms() {
            let args: Vec<u32> = term
                .arguments
                .iter()
                .map(|id| values[indices[id]])
                .collect();
            let value = if term.sort != worker.base.snapshot().bool_sort() {
                let TheoryValueKind::EClass(root) =
                    worker.solver.theory().value(term.id).unwrap().kind
                else {
                    panic!("expected a UF value")
                };
                root.0
            } else {
                u32::from(match term.operator {
                    Operator::BitVector(_) => unreachable!("QF_UF fixture"),
                    Operator::BoolConst(value) => value,
                    Operator::Apply(_) => {
                        worker
                            .solver
                            .model_value(worker.lower(term.literal.unwrap()))
                            == LBool::True
                    }
                    Operator::Not => args[0] == 0,
                    Operator::And => args.iter().all(|&v| v != 0),
                    Operator::Or => args.iter().any(|&v| v != 0),
                    Operator::Implies => {
                        args[..args.len() - 1].contains(&0) || args[args.len() - 1] != 0
                    }
                    Operator::Xor => args.iter().filter(|&&v| v != 0).count() % 2 != 0,
                    Operator::Equal => args.windows(2).all(|pair| pair[0] == pair[1]),
                    Operator::Distinct => {
                        (0..args.len()).all(|i| !args[i + 1..].contains(&args[i]))
                    }
                    Operator::Ite => {
                        if args[0] != 0 {
                            args[1] != 0
                        } else {
                            args[2] != 0
                        }
                    }
                })
            };
            indices.insert(term.id, values.len());
            values.push(value);
        }
        values
    }

    #[test]
    fn two_workers_replay_one_base_with_permuted_private_numbering() {
        for script in [
            "(assert (or p q))(check-sat-assuming ((not p) q q))",
            "(assert (xor p q))(check-sat-assuming (p q))",
            "(assert (= a b))(assert (not (= (f a) (f b))))(check-sat)",
            "(assert (h (xor p q r)))(assert (h (not p)))(check-sat-assuming (q))",
            "(assert (= (ite p a b) a))(assert (not (= a b)))(check-sat-assuming (p))",
            "(assert (= (ite true a b) a))(assert (= b a))(check-sat)",
            "(assert (= (ite false a b) b))(check-sat)",
            "(assert (= (ite p a a) a))(check-sat)",
            "(assert (h (= a a)))(assert (h (or p (not p))))(check-sat)",
            "(assert (= a b))(assert (= (f a) (f b)))(check-sat)",
            "(assert (h p))(assert (not (h q)))(check-sat-assuming (p (not q)))",
            "(assert (h p))(assert (not (h q)))(check-sat-assuming (p q))",
            "(assert p)(assert (not p))(check-sat)",
            "(check-sat)",
        ] {
            let checks = fixture(script);
            let (snapshot, control) = &checks[0];
            let base = build_worker_base(snapshot.clone(), control).unwrap();
            let mut first = WorkerInstance::new(base.clone(), snapshot, control).unwrap();
            let mut second = permuted(base.clone(), control);
            assert!(WorkerBase::same_base(&first.base, &second.base));
            assert!(Arc::ptr_eq(first.base.snapshot(), snapshot));
            assert_eq!(first.base.terms(), second.base.terms());
            assert_eq!(first.base.atoms(), second.base.atoms());
            assert_eq!(first.base.clauses(), second.base.clauses());
            assert_eq!(first.base.snapshot().assumptions(), snapshot.assumptions());
            assert_eq!(first.base.snapshot().assertions(), snapshot.assertions());
            assert_eq!(first.assumptions.len(), base.assumptions().len());
            assert_ne!(first.base_to_local, second.base_to_local);
            for (&base_lit, (&left, &right)) in base
                .assumptions()
                .iter()
                .zip(first.assumptions.iter().zip(&second.assumptions))
            {
                assert_eq!(left, first.lower(base_lit));
                assert_eq!(right, second.lower(base_lit));
            }
            let expected = match solve(snapshot, control, &mut EngineStats::default()) {
                EngineAnswer::Sat(_) => SolveResult::Sat,
                EngineAnswer::Unsat(_) => SolveResult::Unsat,
                _ => panic!("expected a decided ordinary solve"),
            };
            assert_eq!(first.solve(control), expected, "{script}");
            assert_eq!(second.solve(control), expected, "{script}");
            for worker in [&mut first, &mut second] {
                worker.solver.validate_artifacts(snapshot).unwrap();
                if expected == SolveResult::Sat {
                    validate_term_values(snapshot, &model_values(worker), control).unwrap();
                }
            }
        }
    }

    #[test]
    fn semantic_atom_round_trips_through_each_worker() {
        let checks =
            fixture("(assert (h (not p)))(assert (or (= a b) (= b a)))(check-sat-assuming (p))");
        let (snapshot, control) = &checks[0];
        let base = build_worker_base(snapshot.clone(), control).unwrap();
        let first = WorkerInstance::new(base.clone(), snapshot, control).unwrap();
        let second = permuted(base.clone(), control);
        assert!(base.atoms().len() > 2);
        for atom in base.atoms() {
            for negated in [false, true] {
                for (producer, receiver) in [(&first, &second), (&second, &first)] {
                    let local = producer.atom_literal(snapshot, atom.atom, negated).unwrap();
                    assert_eq!(
                        producer.solver.theory().atom_lit(atom.atom),
                        Some(producer.lower(atom.literal))
                    );
                    if base.variables()[atom.literal.variable.index()] == BaseVariable::Constant {
                        assert!(matches!(
                            producer.export_atom(snapshot, &local, atom.atom),
                            Err(WorkerError::UnpublishableLiteral)
                        ));
                        continue;
                    }
                    let published = producer.export_atom(snapshot, &local, atom.atom).unwrap();
                    assert_eq!(published.atom, atom.atom);
                    assert_eq!(published.negated, negated);
                    let imported = receiver.import_atom(snapshot, &published).unwrap();
                    let expected = receiver.atom_literal(snapshot, atom.atom, negated).unwrap();
                    assert_eq!(imported.literal(), expected.literal());
                    let back = receiver
                        .export_atom(snapshot, &imported, atom.atom)
                        .unwrap();
                    assert_eq!(
                        producer.import_atom(snapshot, &back).unwrap().literal(),
                        local.literal()
                    );
                }
            }
        }
    }

    #[test]
    fn private_and_definition_literals_are_not_publishable() {
        let checks = fixture("(assert (h (xor p q r)))(check-sat-assuming (p))");
        let (snapshot, control) = &checks[0];
        let base = build_worker_base(snapshot.clone(), control).unwrap();
        let mut first = WorkerInstance::new(base.clone(), snapshot, control).unwrap();
        let mut second = permuted(base.clone(), control);
        let atom = base.atoms()[0].atom;
        let private = second.new_private_literal();
        assert!(matches!(
            second.export_atom(snapshot, &private, atom),
            Err(WorkerError::UnmappedPrivateLiteral)
        ));
        for (index, origin) in base.variables().iter().enumerate() {
            if *origin == BaseVariable::SemanticAtom {
                continue;
            }
            let literal = WorkerLiteral {
                worker: first.identity.clone(),
                literal: first.base_to_local[index].pos(),
            };
            assert!(matches!(
                first.export_atom(snapshot, &literal, atom),
                Err(WorkerError::UnpublishableLiteral)
            ));
        }
        let original = first.atom_literal(snapshot, atom, false).unwrap();
        let collision = WorkerLiteral {
            worker: second.identity.clone(),
            literal: original.literal(),
        };
        assert!(matches!(
            second.export_atom(snapshot, &original, atom),
            Err(WorkerError::ForeignWorker)
        ));
        assert!(second.export_atom(snapshot, &collision, atom).is_err());
        let shared = first.export_atom(snapshot, &original, atom).unwrap();
        let imported = second.import_atom(snapshot, &shared).unwrap();
        assert_eq!(
            imported.literal(),
            second
                .atom_literal(snapshot, atom, false)
                .unwrap()
                .literal()
        );
        for worker in [&mut first, &mut second] {
            assert_eq!(worker.solve(control), SolveResult::Sat);
            validate_term_values(snapshot, &model_values(worker), control).unwrap();
        }
    }

    #[test]
    fn scope_or_assumption_change_rejects_old_worker_import() {
        let checks = fixture(
            "(check-sat-assuming (p q))(check-sat-assuming (q p))\
            (check-sat-assuming (p q p))(check-sat-assuming ((not p) q))\
            (check-sat-assuming (p q))(push 1)(assert p)(check-sat-assuming (p q))\
            (pop 1)(check-sat-assuming (p q))(reset)(declare-const p Bool)\
            (declare-const q Bool)(check-sat-assuming (p q))",
        );
        let (snapshot, control) = &checks[0];
        let base = build_worker_base(snapshot.clone(), control).unwrap();
        let producer = WorkerInstance::new(base.clone(), snapshot, control).unwrap();
        let atom = base.atoms()[0].atom;
        let local = producer.atom_literal(snapshot, atom, false).unwrap();
        let shared = producer.export_atom(snapshot, &local, atom).unwrap();
        let rebuilt = build_worker_base(snapshot.clone(), control).unwrap();
        let receiver = WorkerInstance::new(rebuilt, snapshot, control).unwrap();
        assert!(matches!(
            receiver.import_atom(snapshot, &shared),
            Err(WorkerError::Base(BaseError::IncompatibleCapture))
        ));
        for (changed, control) in &checks[1..] {
            assert!(matches!(
                WorkerInstance::new(base.clone(), changed, control),
                Err(WorkerError::Base(BaseError::IncompatibleCapture))
            ));
            assert!(matches!(
                producer.export_atom(changed, &local, atom),
                Err(WorkerError::Base(BaseError::IncompatibleCapture))
            ));
            let fresh = build_worker_base(changed.clone(), control).unwrap();
            let mut receiver = WorkerInstance::new(fresh, changed, control).unwrap();
            let before = receiver.solver.num_vars();
            assert!(matches!(
                receiver.import_atom(changed, &shared),
                Err(WorkerError::Base(BaseError::IncompatibleCapture))
            ));
            assert_eq!(receiver.solver.num_vars(), before);
            assert_eq!(receiver.solve(control), SolveResult::Sat);
        }
    }

    #[test]
    fn stale_or_unmapped_literal_fails_before_publication() {
        let checks = fixture("(check-sat-assuming (p q))");
        let (snapshot, control) = &checks[0];
        let base = build_worker_base(snapshot.clone(), control).unwrap();
        let mut worker = WorkerInstance::new(base.clone(), snapshot, control).unwrap();
        let private = worker.new_private_literal();
        let atom = base.atoms()[0].atom;
        let out_of_range = WorkerLiteral {
            worker: worker.identity.clone(),
            literal: Var(worker.solver.num_vars()).pos(),
        };
        for literal in [&private, &out_of_range] {
            assert!(matches!(
                worker.export_atom(snapshot, literal, atom),
                Err(WorkerError::UnmappedPrivateLiteral)
            ));
        }
        let other = worker
            .atom_literal(snapshot, base.atoms()[1].atom, false)
            .unwrap();
        assert!(matches!(
            worker.export_atom(snapshot, &other, atom),
            Err(WorkerError::Base(BaseError::UnmappedAtom))
        ));
        assert_eq!(worker.solve(control), SolveResult::Sat);
        validate_term_values(snapshot, &model_values(&worker), control).unwrap();
    }

    #[test]
    fn worker_rejects_invalid_allocation_and_stops_before_replay() {
        let checks = fixture("(check-sat-assuming (p q))");
        let (snapshot, control) = &checks[0];
        let base = build_worker_base(snapshot.clone(), control).unwrap();
        let count = base.variables().len();
        for order in [vec![], vec![0; count], (1..=count).collect()] {
            assert!(matches!(
                WorkerInstance::materialize(base.clone(), snapshot, control, &order, 0),
                Err(WorkerError::InvalidAllocation)
            ));
        }
        let token = crate::query::CancellationToken::new();
        let cancelled = CheckControl::new(&crate::query::CheckLimits {
            cancellation: Some(token.clone()),
            ..crate::query::CheckLimits::default()
        });
        token.cancel();
        assert!(matches!(
            WorkerInstance::new(base, snapshot, &cancelled),
            Err(WorkerError::Base(BaseError::Stopped(_)))
        ));
    }
}
