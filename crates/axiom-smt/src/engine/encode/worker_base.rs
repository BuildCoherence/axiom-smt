//! Freezes one encoding of a query for two workers to search.

use super::super::sat::certificate::{NoLrat, ProofPolicy};
use super::*;

#[derive(Default)]
pub(super) struct BaseRecording {
    clauses: Vec<super::super::worker::base::BaseClause<ArtifactId>>,
    atoms: Vec<super::super::worker::base::BaseAtom>,
}

impl TransientCertificateSink for BaseRecording {
    type Failure = std::convert::Infallible;
    const CHECK_TRANSIENT: bool = false;

    fn check_transient(
        &mut self,
        _evidence: crate::certify::TransientEvidence,
    ) -> Result<(), Self::Failure> {
        Ok(())
    }
}

impl CertificateEmission for BaseRecording {
    const ENABLED: bool = false;
    const RECORD_BASE: bool = true;

    fn before_clause(
        &mut self,
        clause: &[Lit],
        source: ClauseSource,
        artifact: ArtifactId,
    ) -> bool {
        debug_assert_ne!(source, ClauseSource::Symmetry);
        self.clauses.push(super::super::worker::base::BaseClause {
            literals: clause
                .iter()
                .copied()
                .map(super::super::worker::base::BaseLit::from_encoder)
                .collect(),
            artifact,
        });
        true
    }

    fn registered_atom(&mut self, atom: AtomId, kind: AtomKind, lit: Lit) {
        self.atoms.push(super::super::worker::base::BaseAtom {
            atom,
            kind,
            literal: super::super::worker::base::BaseLit::from_encoder(lit),
        });
    }
}

impl ProofPolicy for BaseRecording {
    type ProofClauses = NoLrat;
}

#[cfg_attr(
    not(test),
    allow(dead_code, reason = "Only tests start the second worker.")
)]
pub(crate) fn build_worker_base(
    snapshot: std::sync::Arc<QuerySnapshot>,
    control: &CheckControl,
) -> Result<
    std::sync::Arc<super::super::worker::base::WorkerBase>,
    super::super::worker::base::BaseError,
> {
    use super::super::worker::base::{
        BaseError, BaseLit, BaseTerm, BaseVariable, FrozenEncoding, WorkerBase,
    };
    let dag = Dag::build(&snapshot, control).map_err(BaseError::Stopped)?;
    let mut encoder = Encoder::new_with_certificate(&snapshot, &dag, BaseRecording::default())
        .unwrap_or_else(|_| unreachable!("the base recorder cannot reject"));
    let abort = |reason| match reason {
        EncodeAbort::Stopped(reason) => BaseError::Stopped(reason),
        EncodeAbort::Certificate | EncodeAbort::Projection => {
            unreachable!("the fresh base recorder cannot reject")
        }
    };
    encoder.encode(control).map_err(abort)?;
    encoder.assert_implied_equalities().map_err(abort)?;
    control.poll().map_err(BaseError::Stopped)?;
    encoder
        .candidate
        .validate_for(&encoder.solver)
        .map_err(BaseError::Artifact)?;
    let terms = (0..dag.len() as u32)
        .map(|id| BaseTerm {
            id: dag.ir_id(id),
            operator: dag.node(id).operator,
            sort: dag.node(id).sort,
            arguments: dag.args(id).iter().map(|&child| dag.ir_id(child)).collect(),
            literal: (encoder.lits[id as usize] != NO_LIT)
                .then(|| BaseLit::from_encoder(encoder.lits[id as usize])),
            shared: encoder.node_cell(id) != NO_NODE
                || encoder.proxy_cell(id) != NO_NODE
                || encoder.bool_node_cell(id) != NO_NODE,
        })
        .collect();
    let variables = (0..encoder.solver.num_vars())
        .map(|index| {
            if index == encoder.true_lit.var().0 {
                BaseVariable::Constant
            } else {
                BaseVariable::Definition
            }
        })
        .collect();
    let assumptions = encoder
        .assumption_lits()
        .into_iter()
        .map(BaseLit::from_encoder)
        .collect();
    encoder
        .candidate
        .validate_for(&encoder.solver)
        .map_err(BaseError::Artifact)?;
    let exported = encoder
        .solver
        .take_checked_artifacts(&snapshot)
        .map_err(BaseError::Artifact)?;
    let reconstruction = encoder
        .reconstruction_log(&exported.ids)
        .map_err(BaseError::Artifact)?;
    let ids = exported.ids;
    let artifacts = exported.ledger;
    let recording = encoder.engine.solver.certificate;
    WorkerBase::freeze(
        snapshot,
        dag,
        FrozenEncoding {
            terms,
            variables,
            assumptions,
            clauses: recording
                .clauses
                .into_iter()
                .map(|clause| {
                    ids.answer_id(clause.artifact).map(|artifact| {
                        super::super::worker::base::BaseClause {
                            literals: clause.literals,
                            artifact,
                        }
                    })
                })
                .collect::<Result<_, _>>()
                .map_err(BaseError::Artifact)?,
            atoms: recording.atoms,
            artifacts,
            reconstruction,
        },
    )
}

#[cfg(test)]
mod tests {
    use super::super::super::worker::base::BaseLit;
    use super::super::tests::{cases, prepared_script};
    use super::*;

    #[test]
    fn worker_base_recorder_preserves_raw_clause_stream_and_hub_bindings() {
        for &(_, script, _) in cases::CASES {
            let input = format!("{script}(check-sat)");
            let (_session, snapshot, control) = prepared_script(&input);
            let dag = Dag::build(&snapshot, &control).unwrap();
            let mut ordinary = Encoder::new(&snapshot, &dag);
            ordinary.encode(&control).unwrap();
            ordinary.assert_implied_equalities().unwrap();
            let mut recording =
                Encoder::new_with_certificate(&snapshot, &dag, BaseRecording::default())
                    .unwrap_or_else(|_| unreachable!());
            recording.encode(&control).unwrap();
            recording.assert_implied_equalities().unwrap();
            assert_eq!(ordinary.submitted_clauses, recording.submitted_clauses);
            let recorded: Vec<Vec<_>> = recording
                .solver
                .certificate
                .clauses
                .iter()
                .map(|clause| {
                    clause
                        .literals
                        .iter()
                        .map(|literal| Var(literal.variable.index() as u32).lit(literal.negative))
                        .collect()
                })
                .collect();
            assert_eq!(recorded, ordinary.submitted_clauses);
            for (atom, literal) in recording.solver.theory().atom_bindings() {
                assert!(recording.solver.certificate.atoms.iter().any(|binding| {
                    binding.atom == atom && binding.literal == BaseLit::from_encoder(literal)
                }));
            }
            for binding in &recording.solver.certificate.atoms {
                assert_eq!(
                    recording.solver.theory().atom_lit(binding.atom),
                    Some(
                        Var(binding.literal.variable.index() as u32).lit(binding.literal.negative)
                    )
                );
            }
        }
    }
}
