use std::sync::Arc;

use crate::check_control::StopReason;
use crate::query::{QueryCaptureIdentity, QuerySnapshot};
use crate::term::{Operator, Sort};

use super::super::artifact::{
    AnswerArtifactId, ArtifactError, CheckedArtifactLedger, SingleQueryKey,
};
use super::super::dag::Dag;
use super::super::hash::FxHashMap;
use super::super::ir::{AtomId, AtomKind, IrId};
use super::super::lit::Lit;
use super::super::reconstruct::ReconstructionLog;

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(crate) struct BaseVarId(u32);

impl BaseVarId {
    pub(crate) fn index(self) -> usize {
        self.0 as usize
    }
}

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(crate) struct BaseLit {
    pub(crate) variable: BaseVarId,
    pub(crate) negative: bool,
}

impl BaseLit {
    pub(crate) fn from_encoder(literal: Lit) -> Self {
        Self {
            variable: BaseVarId(literal.var().0),
            negative: literal.is_negated(),
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum BaseVariable {
    Constant,
    Definition,
    SemanticAtom,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct BaseTerm {
    pub(crate) id: IrId,
    pub(crate) operator: Operator,
    pub(crate) sort: Sort,
    pub(crate) arguments: Box<[IrId]>,
    pub(crate) literal: Option<BaseLit>,
    pub(crate) shared: bool,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct BaseAtom {
    pub(crate) atom: AtomId,
    pub(crate) kind: AtomKind,
    pub(crate) literal: BaseLit,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct BaseClause<I = AnswerArtifactId> {
    pub(crate) literals: Box<[BaseLit]>,
    pub(crate) artifact: I,
}

#[derive(Debug)]
pub(crate) enum BaseError {
    Stopped(StopReason),
    Artifact(ArtifactError),
    IncompatibleCapture,
    UnmappedAtom,
    InvalidLiteral,
    ConflictingAtom,
}

pub(crate) struct FrozenEncoding {
    pub(crate) terms: Vec<BaseTerm>,
    pub(crate) variables: Vec<BaseVariable>,
    pub(crate) clauses: Vec<BaseClause>,
    pub(crate) assumptions: Vec<BaseLit>,
    pub(crate) atoms: Vec<BaseAtom>,
    pub(crate) artifacts: CheckedArtifactLedger,
    pub(crate) reconstruction: ReconstructionLog,
}

pub(crate) struct WorkerBase {
    snapshot: Arc<QuerySnapshot>,
    capture: QueryCaptureIdentity,
    query: Arc<SingleQueryKey>,
    dag: Dag,
    encoding: FrozenEncoding,
    atom_indices: FxHashMap<AtomId, usize>,
    literal_atoms: Vec<Vec<usize>>,
}

impl WorkerBase {
    pub(crate) fn freeze(
        snapshot: Arc<QuerySnapshot>,
        dag: Dag,
        mut encoding: FrozenEncoding,
    ) -> Result<Arc<Self>, BaseError> {
        encoding
            .artifacts
            .validate_for(&snapshot)
            .map_err(BaseError::Artifact)?;
        let count = encoding.variables.len();
        let valid_literal = |literal: BaseLit| {
            if literal.variable.index() < count {
                Ok(())
            } else {
                Err(BaseError::InvalidLiteral)
            }
        };
        for clause in &encoding.clauses {
            encoding
                .artifacts
                .try_get(clause.artifact)
                .map_err(BaseError::Artifact)?;
            for &literal in &clause.literals {
                valid_literal(literal)?;
            }
        }
        for &literal in &encoding.assumptions {
            valid_literal(literal)?;
        }
        for term in &encoding.terms {
            if let Some(literal) = term.literal {
                valid_literal(literal)?;
            }
        }
        let mut atom_indices = FxHashMap::default();
        let mut atoms = Vec::<BaseAtom>::new();
        let mut literal_atoms = vec![Vec::new(); count];
        for atom in encoding.atoms {
            valid_literal(atom.literal)?;
            if let Some(&index) = atom_indices.get(&atom.atom) {
                if atoms[index] != atom {
                    return Err(BaseError::ConflictingAtom);
                }
                continue;
            }
            let index = atoms.len();
            atom_indices.insert(atom.atom, index);
            literal_atoms[atom.literal.variable.index()].push(index);
            if encoding.variables[atom.literal.variable.index()] != BaseVariable::Constant {
                encoding.variables[atom.literal.variable.index()] = BaseVariable::SemanticAtom;
            }
            atoms.push(atom);
        }
        encoding.atoms = atoms;
        Ok(Arc::new(Self {
            capture: snapshot.capture_identity(),
            query: dag.single_query_key(),
            snapshot,
            dag,
            encoding,
            atom_indices,
            literal_atoms,
        }))
    }

    pub(crate) fn validate_for(&self, snapshot: &QuerySnapshot) -> Result<(), BaseError> {
        if !self.capture.same_identity(&snapshot.capture_identity())
            || !self.query.is_valid_for(snapshot)
        {
            return Err(BaseError::IncompatibleCapture);
        }
        Ok(())
    }

    pub(crate) fn same_base(left: &Arc<Self>, right: &Arc<Self>) -> bool {
        Arc::ptr_eq(left, right)
            && left.capture.same_identity(&right.capture)
            && left.query.is_valid_for(&right.snapshot)
    }

    pub(crate) fn atom_literal(
        &self,
        snapshot: &QuerySnapshot,
        atom: AtomId,
    ) -> Result<BaseLit, BaseError> {
        self.validate_for(snapshot)?;
        let index = self
            .atom_indices
            .get(&atom)
            .ok_or(BaseError::UnmappedAtom)?;
        Ok(self.encoding.atoms[*index].literal)
    }

    pub(crate) fn literal_atom(
        &self,
        snapshot: &QuerySnapshot,
        literal: BaseLit,
        atom: AtomId,
    ) -> Result<AtomKind, BaseError> {
        self.validate_for(snapshot)?;
        let indices = self
            .literal_atoms
            .get(literal.variable.index())
            .ok_or(BaseError::InvalidLiteral)?;
        indices
            .iter()
            .map(|&index| self.encoding.atoms[index])
            .find(|binding| binding.atom == atom && binding.literal == literal)
            .map(|binding| binding.kind)
            .ok_or(BaseError::UnmappedAtom)
    }

    pub(crate) fn snapshot(&self) -> &Arc<QuerySnapshot> {
        &self.snapshot
    }
    pub(crate) fn dag(&self) -> &Dag {
        &self.dag
    }
    pub(crate) fn terms(&self) -> &[BaseTerm] {
        &self.encoding.terms
    }
    pub(crate) fn variables(&self) -> &[BaseVariable] {
        &self.encoding.variables
    }
    pub(crate) fn clauses(&self) -> &[BaseClause] {
        &self.encoding.clauses
    }
    pub(crate) fn assumptions(&self) -> &[BaseLit] {
        &self.encoding.assumptions
    }
    pub(crate) fn atoms(&self) -> &[BaseAtom] {
        &self.encoding.atoms
    }
    pub(crate) fn artifacts(&self) -> &CheckedArtifactLedger {
        &self.encoding.artifacts
    }
    pub(crate) fn reconstruction(&self) -> &ReconstructionLog {
        &self.encoding.reconstruction
    }
}

#[cfg(test)]
pub(super) mod tests {
    use super::*;
    use crate::check_control::CheckControl;
    use crate::command::{execute, CommandOutcomeKind, CommandRequest};
    use crate::engine::encode::{build_worker_base, solve, EngineAnswer, EngineStats};
    use crate::engine::reconstruct::EngineCandidate;
    use crate::engine::sat::{SolveResult, Solver};
    use crate::engine::theory::NoTheory;
    use crate::query::{CancellationToken, CheckLimits};
    use crate::reader::{ReadOutcome, SExprReader};
    use crate::session::Session;

    pub(crate) fn captures(script: &str) -> Vec<(Arc<QuerySnapshot>, CheckControl)> {
        let mut session = Session::new();
        let mut reader = SExprReader::new("worker-base.smt2");
        reader.feed(script.as_bytes()).unwrap();
        reader.finish();
        let mut captures = Vec::new();
        while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
            let outcome = execute(&mut session, form, CheckLimits::default()).unwrap();
            if let CommandOutcomeKind::Request(CommandRequest::Check(prepared)) = outcome.kind {
                let (snapshot, control) = prepared.into_ready().unwrap();
                captures.push((Arc::new(snapshot), control));
            }
        }
        captures
    }

    #[test]
    fn worker_base_numbering_repeats_for_exact_and_permuted_inputs() {
        for assertions in [
            "(assert (or p q))(assert (xor p q))",
            "(assert (xor p q))(assert (or q p))",
            "(assert (= (ite p a b) a))(assert (= b a))",
            "(assert (= b a))(assert (= (ite p a b) a))",
            "(assert (= (f a) (f b)))(assert (or (= a b) p))",
            "(assert (or p (= b a)))(assert (= (f b) (f a)))",
        ] {
            let input = format!(
                "(declare-sort U 0)(declare-const a U)(declare-const b U)\
                (declare-fun f (U) U)(declare-const p Bool)(declare-const q Bool)\
                {assertions}(check-sat-assuming (p (not q) p))"
            );
            let checks = captures(&input);
            let (snapshot, control) = &checks[0];
            let first = build_worker_base(snapshot.clone(), control).unwrap();
            let second = build_worker_base(snapshot.clone(), control).unwrap();
            assert!(Arc::ptr_eq(first.snapshot(), snapshot));
            assert_eq!(first.terms(), second.terms());
            assert_eq!(first.variables(), second.variables());
            assert_eq!(first.atoms(), second.atoms());
            assert_eq!(first.clauses().len(), second.clauses().len());
            for (left, right) in first.clauses().iter().zip(second.clauses()) {
                assert_eq!(left.literals, right.literals);
                assert_eq!(left.artifact.index(), right.artifact.index());
                assert_ne!(left.artifact.identity(), right.artifact.identity());
                assert!(second.artifacts().try_get(left.artifact).is_err());
            }
            assert_eq!(first.assumptions(), second.assumptions());
            assert_eq!(first.assumptions().len(), 3);
            assert_eq!(first.assumptions()[0], first.assumptions()[2]);
            assert_eq!(
                first
                    .snapshot()
                    .assertions()
                    .iter()
                    .map(|a| a.id)
                    .collect::<Vec<_>>(),
                snapshot
                    .assertions()
                    .iter()
                    .map(|a| a.id)
                    .collect::<Vec<_>>()
            );
            assert_eq!(first.snapshot().assumptions(), snapshot.assumptions());
            assert_eq!(
                first.reconstruction().record_count(),
                second.reconstruction().record_count()
            );
            assert!(WorkerBase::same_base(&first, &first.clone()));
            assert!(!WorkerBase::same_base(&first, &second));
            for (left, right) in first.clauses().iter().zip(second.clauses()) {
                assert_eq!(
                    first.artifacts().try_get(left.artifact).unwrap(),
                    second.artifacts().try_get(right.artifact).unwrap()
                );
            }
        }
    }

    #[test]
    fn worker_base_atoms_round_trip_and_auxiliaries_have_no_atom() {
        let checks = captures(
            "(declare-sort U 0)(declare-const a U)(declare-const b U)\
            (declare-fun h (Bool) Bool)(declare-const p Bool)(declare-const q Bool)(declare-const r Bool)\
            (assert (h (xor p q r)))(assert (or (= a b) (= b a)))\
            (check-sat-assuming (p))",
        );
        let (snapshot, control) = &checks[0];
        let base = build_worker_base(snapshot.clone(), control).unwrap();
        assert!(!base.atoms().is_empty());
        let arena = snapshot.ir_arena().unwrap().read().unwrap();
        for atom in base.atoms() {
            assert_eq!(arena.atom(atom.atom).unwrap(), atom.kind);
            let literal = base.atom_literal(snapshot, atom.atom).unwrap();
            assert_eq!(literal, atom.literal);
            assert_eq!(
                base.literal_atom(snapshot, literal, atom.atom).unwrap(),
                atom.kind
            );
            let flipped = BaseLit {
                negative: !literal.negative,
                ..literal
            };
            assert!(matches!(
                base.literal_atom(snapshot, flipped, atom.atom),
                Err(BaseError::UnmappedAtom)
            ));
        }
        let definition = base
            .variables()
            .iter()
            .position(|v| *v == BaseVariable::Definition)
            .unwrap();
        assert!(base.literal_atoms[definition].is_empty());
        let auxiliary = BaseLit {
            variable: BaseVarId(definition as u32),
            negative: false,
        };
        assert!(matches!(
            base.literal_atom(snapshot, auxiliary, base.atoms()[0].atom),
            Err(BaseError::UnmappedAtom)
        ));
        let absent = BaseLit {
            variable: BaseVarId(base.variables().len() as u32),
            negative: false,
        };
        assert!(matches!(
            base.literal_atom(snapshot, absent, base.atoms()[0].atom),
            Err(BaseError::InvalidLiteral)
        ));
    }

    #[test]
    fn worker_base_rejects_changed_scope_assumptions_and_capture() {
        let checks = captures(
            "(declare-const p Bool)(declare-const q Bool)\
            (check-sat-assuming (p q))\
            (check-sat-assuming (q p))\
            (check-sat-assuming (p q p))\
            (check-sat-assuming ((not p) q))\
            (check-sat-assuming (p q))\
            (push 1)(assert p)(check-sat-assuming (p q))\
            (pop 1)(check-sat-assuming (p q))\
            (reset)(declare-const p Bool)(declare-const q Bool)\
            (check-sat-assuming (p q))",
        );
        assert_eq!(checks.len(), 8);
        let (original, control) = &checks[0];
        let base = build_worker_base(original.clone(), control).unwrap();
        base.validate_for(&original.clone()).unwrap();
        let atom = base.atoms()[0].atom;
        for (snapshot, control) in &checks[1..] {
            let replacement = build_worker_base(snapshot.clone(), control).unwrap();
            assert!(!WorkerBase::same_base(&base, &replacement));
            assert!(matches!(
                base.validate_for(snapshot),
                Err(BaseError::IncompatibleCapture)
            ));
            assert!(matches!(
                base.atom_literal(snapshot, atom),
                Err(BaseError::IncompatibleCapture)
            ));
            assert!(base.artifacts().validate_for(snapshot).is_err());
        }
    }

    #[test]
    fn worker_base_frozen_provenance_and_reconstruction_restore_original_values() {
        let checks = captures(
            "(declare-sort U 0)(declare-const a U)(declare-const b U)\
            (declare-const p Bool)(declare-fun h (Bool) Bool)\
            (assert (= (ite p a b) a))(assert (h (or p (not p))))\
            (check-sat-assuming (p))",
        );
        let (snapshot, control) = &checks[0];
        let base = build_worker_base(snapshot.clone(), control).unwrap();
        let mut stats = EngineStats::default();
        let values = match solve(snapshot, control, &mut stats) {
            EngineAnswer::Sat(mut candidate) => {
                candidate.reconstruct(snapshot).unwrap();
                candidate.into_parts().0
            }
            _ => panic!("expected a satisfiable source query"),
        };
        assert!(base.reconstruction().record_count() > base.terms().len());
        let mut supports = Vec::new();
        for clause in base.clauses() {
            let metadata = base.artifacts().try_get(clause.artifact).unwrap();
            metadata.validate_for(snapshot).unwrap();
            supports.extend_from_slice(metadata.provenance().as_slice());
        }
        for assertion in snapshot.assertions() {
            assert!(supports.contains(&assertion.id));
        }
        let owned = Arc::try_unwrap(base).unwrap_or_else(|_| panic!("one base owner"));
        let mut candidate = EngineCandidate::new(
            values,
            owned.encoding.reconstruction,
            owned.encoding.artifacts,
        );
        candidate.reconstruct(snapshot).unwrap();
    }

    #[test]
    fn worker_base_boolean_cnf_replays_exact_assumptions() {
        for (script, expected) in [
            (
                "(assert (or p q))(check-sat-assuming ((not p) q))",
                SolveResult::Sat,
            ),
            (
                "(assert (xor p q))(check-sat-assuming (p q))",
                SolveResult::Unsat,
            ),
            ("(assert p)(assert (not p))(check-sat)", SolveResult::Unsat),
            (
                "(assert (ite p q (not q)))(check-sat-assuming (p (not q)))",
                SolveResult::Unsat,
            ),
        ] {
            let checks = captures(&format!(
                "(declare-const p Bool)(declare-const q Bool){script}"
            ));
            let (snapshot, control) = &checks[0];
            let base = build_worker_base(snapshot.clone(), control).unwrap();
            let mut solver = Solver::new(NoTheory);
            let variables: Vec<_> = base.variables().iter().map(|_| solver.new_var()).collect();
            let lower =
                |literal: BaseLit| variables[literal.variable.index()].lit(literal.negative);
            for clause in base.clauses() {
                solver.add_clause(
                    &clause
                        .literals
                        .iter()
                        .copied()
                        .map(lower)
                        .collect::<Vec<_>>(),
                );
            }
            let assumptions = base
                .assumptions()
                .iter()
                .copied()
                .map(lower)
                .collect::<Vec<_>>();
            assert_eq!(solver.solve(&assumptions, &mut || false), expected);
        }
    }

    #[test]
    fn worker_base_is_send_sync_and_stops_before_freezing() {
        fn assert_send_sync<T: Send + Sync>() {}
        assert_send_sync::<WorkerBase>();
        let cancellation = CancellationToken::new();
        let mut session = Session::new();
        let prepared = session
            .prepare_controlled_query(
                &[],
                CheckLimits {
                    cancellation: Some(cancellation.clone()),
                    ..CheckLimits::default()
                },
            )
            .unwrap();
        let (snapshot, control) = prepared.into_ready().unwrap();
        cancellation.cancel();
        assert!(matches!(
            build_worker_base(Arc::new(snapshot), &control),
            Err(BaseError::Stopped(_))
        ));
    }
}
