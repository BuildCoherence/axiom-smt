//! Retention-signal tests: the SAT core tells the sink when a stored transient
//! clause (Learnt or Explanation) leaves the database, at both deletion sites.

use crate::certify::{TransientCertificateFailure, TransientCertificateSink, TransientEvidence};
use crate::engine::artifact::ArtifactId;
use crate::engine::lit::Lit;
use crate::engine::sat::certificate::ProofPolicy;
use crate::engine::sat::clause::Kind;
use crate::engine::sat::lrat::NoLrat;
use crate::engine::sat::{Reason, Solver};
use crate::engine::theory::NoTheory;

/// Records every deletion signal the SAT core emits, sorted by body.
#[derive(Default)]
struct DeletionProbe {
    deletions: Vec<(Vec<Lit>, ArtifactId)>,
}

impl ProofPolicy for DeletionProbe {
    type ProofClauses = NoLrat;
    const CAPTURE_ROOTS: bool = true;
    fn transient_clause_deleted(&mut self, body: &[Lit], artifact: ArtifactId) {
        let mut literals = body.to_vec();
        literals.sort_unstable();
        self.deletions.push((literals, artifact));
    }
}

impl TransientCertificateSink for DeletionProbe {
    type Failure = TransientCertificateFailure;
    const CHECK_TRANSIENT: bool = false;
    fn check_transient(
        &mut self,
        _evidence: TransientEvidence,
    ) -> Result<(), TransientCertificateFailure> {
        Ok(())
    }
}

fn signals_for(solver: &Solver<NoTheory, DeletionProbe>, body: &[Lit]) -> bool {
    let mut want = body.to_vec();
    want.sort_unstable();
    let artifact = solver.local_artifact;
    solver
        .certificate
        .deletions
        .iter()
        .any(|(lits, got)| lits == &want && *got == artifact)
}

/// A reduction that deletes a learned clause (candidate loop) and an unlocked
/// explanation clause (explanation loop) signals at BOTH deletion sites.
#[test]
fn reduction_signals_both_deletion_sites() {
    let mut solver = Solver::new_with_certificate(NoTheory, DeletionProbe::default());
    let artifact = solver.local_artifact;

    // A high-glue learned clause: it is the top candidate and is deleted by the
    // candidate loop; a low-glue one keeps the candidate target nonzero.
    let (a, b, c) = (solver.new_var(), solver.new_var(), solver.new_var());
    let learned = vec![a.neg(), b.neg(), c.neg()];
    solver.add_learnt_clause(&learned, 12, artifact);
    let (x, y, z) = (solver.new_var(), solver.new_var(), solver.new_var());
    solver.add_learnt_clause(&[x.neg(), y.neg(), z.neg()], 9, artifact);

    // An explanation clause whose first literal is unassigned, so it is not
    // locked and the explanation loop deletes it.
    let (e1, e2, e3) = (solver.new_var(), solver.new_var(), solver.new_var());
    let explanation = vec![e1.pos(), e2.neg(), e3.neg()];
    let ec = solver
        .arena
        .alloc(&explanation, Kind::Explanation, 0, artifact);
    solver.explanations.push(ec);

    solver.reduce();

    assert!(
        signals_for(&solver, &learned),
        "learned deletion must signal"
    );
    assert!(
        signals_for(&solver, &explanation),
        "explanation deletion must signal"
    );
}

/// Root-satisfied removal of a learned clause also signals.
#[test]
fn root_satisfied_learned_deletion_signals() {
    let mut solver = Solver::new_with_certificate(NoTheory, DeletionProbe::default());
    let artifact = solver.local_artifact;
    let (a, b, c) = (solver.new_var(), solver.new_var(), solver.new_var());
    let learned = vec![a.pos(), b.neg(), c.neg()];
    solver.add_learnt_clause(&learned, 12, artifact);
    // Root-satisfy a.pos() so the learned clause is removed by root-satisfied
    // cleanup, not the candidate loop.
    solver.assign(a.pos(), Reason::decision(artifact));
    solver.reduce();
    assert!(
        signals_for(&solver, &learned),
        "root-satisfied learned deletion must signal"
    );
}

/// Deleting a non-linked original clause (neither Learnt nor Explanation) does not signal.
#[test]
fn original_deletion_does_not_signal() {
    let mut solver = Solver::new_with_certificate(NoTheory, DeletionProbe::default());
    let artifact = solver.local_artifact;
    let (a, b, c) = (solver.new_var(), solver.new_var(), solver.new_var());
    let clause = vec![a.pos(), b.pos(), c.pos()];
    assert!(solver.add_clause_with_artifact(&clause, artifact).unwrap());
    let oc = solver
        .originals
        .iter()
        .find(|&&c| solver.arena.lits(c) == clause)
        .copied()
        .unwrap();
    solver.delete_clause(oc);
    assert!(
        solver.certificate.deletions.is_empty(),
        "original deletion must not signal"
    );
}

/// Records every deletion signal the SAT core emits, verbatim (the body is kept
/// in the order the core sent it), so a test can pin that the body is the
/// clause's sorted literals.
#[derive(Default)]
struct RawDeletionProbe {
    deletions: Vec<(Vec<Lit>, ArtifactId)>,
}

impl ProofPolicy for RawDeletionProbe {
    type ProofClauses = NoLrat;
    const CAPTURE_ROOTS: bool = true;
    fn transient_clause_deleted(&mut self, body: &[Lit], artifact: ArtifactId) {
        self.deletions.push((body.to_vec(), artifact));
    }
}

impl TransientCertificateSink for RawDeletionProbe {
    type Failure = TransientCertificateFailure;
    const CHECK_TRANSIENT: bool = false;
    fn check_transient(
        &mut self,
        _evidence: TransientEvidence,
    ) -> Result<(), TransientCertificateFailure> {
        Ok(())
    }
}

/// A learned clause stored, moved by a garbage collection (its CRef changes) and
/// deleted by a reduction: the probe sink receives the deletion signal with the
/// clause's sorted literals, so the store key the signal feeds is the same one
/// the store recorded, independent of where the clause sits in the arena.
#[test]
fn retention_signal_survives_garbage_collection() {
    let mut solver = Solver::new_with_certificate(NoTheory, RawDeletionProbe::default());
    let artifact = solver.local_artifact;

    // A three-literal original at the arena front; deleting it leaves a gap so the
    // compaction below has to move the learned clause to a new CRef.
    let (g0, g1, g2) = (solver.new_var(), solver.new_var(), solver.new_var());
    assert!(solver.add_clause(&[g0.pos(), g1.pos(), g2.pos()]));
    let oc = *solver.originals.last().unwrap();
    solver.delete_clause(oc);

    // Two learned clauses so the reduction's candidate target is nonzero; the
    // high-glue one is the top candidate and the one the reduction deletes. Its
    // literals are stored in a non-sorted order, so an unsorted signal body would
    // differ from the clause's sorted literals.
    let (a1, b1, c1) = (solver.new_var(), solver.new_var(), solver.new_var());
    let learned = vec![c1.neg(), a1.neg(), b1.neg()];
    solver.add_learnt_clause(&learned, 12, artifact);
    let (a2, b2, c2) = (solver.new_var(), solver.new_var(), solver.new_var());
    solver.add_learnt_clause(&[a2.neg(), b2.neg(), c2.neg()], 9, artifact);

    let old = *solver
        .learnts
        .iter()
        .find(|&&c| solver.arena.lits(c) == learned)
        .unwrap();
    solver.collect_garbage_for_test();
    let new = *solver
        .learnts
        .iter()
        .find(|&&c| solver.arena.lits(c) == learned)
        .unwrap();
    assert_ne!(
        old, new,
        "the compaction must move the clause to a new CRef"
    );

    solver.reduce();
    let mut want = learned.clone();
    want.sort_unstable();
    assert!(
        solver
            .certificate
            .deletions
            .iter()
            .any(|(lits, got)| *got == artifact && *lits == want),
        "the deletion signal must carry the clause's sorted literals: {:?}",
        solver.certificate.deletions
    );
}
