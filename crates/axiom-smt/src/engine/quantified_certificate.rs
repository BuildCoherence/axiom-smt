//! The certificate of a lowered query, for the independent quantified checker.
//!
//! The steps admit every assertion of the query exactly as captured, then
//! every lemma in the order it was added: a Skolem lemma with its atom's claim
//! and its witnesses, an instance lemma with its atom's claim and its tuple.
//! An atom is written as its universal claim, never as an identity of the
//! lowering, so the checker binds atoms by the claims' structure. Witness
//! `n` is fresh symbol `n`: Skolem lemmas introduce witnesses in the order the
//! lowering numbered them. The caller cites the accepted facts in a final
//! ground refutation.

use super::{
    index, memory_stop, reserve, ExpansionBudget, Formula, Incomplete, Lowering, MAX_DEPTH,
    MAX_OWNED_NODES,
};
use crate::certify::quantified::{
    ClaimNode, FreshSymbol, InstanceBudget, LemmaClaim, OriginalClaim, QuantifiedStep,
};
use crate::check_control::CheckControl;
use crate::query::quantified::OriginalQueryView;
use crate::query::QuerySnapshot;
use crate::term::quantified::{OriginalFormulaRef, OriginalKind, OriginalNodeId};
use crate::term::Term;

const _: () = assert!(MAX_OWNED_NODES as u64 >= InstanceBudget::DEFAULT_NODES);

impl Lowering {
    #[cfg(test)]
    pub(crate) fn certificate(
        &self,
        snapshot: &QuerySnapshot,
    ) -> Result<Vec<QuantifiedStep>, Incomplete> {
        self.certificate_with(
            snapshot,
            1 << 34,
            &CheckControl::new(&crate::query::CheckLimits::default()),
        )
    }

    /// The query's originals and lemmas, copied under the caller's control.
    pub(crate) fn certificate_with(
        &self,
        snapshot: &QuerySnapshot,
        fact_nodes: u64,
        control: &CheckControl,
    ) -> Result<Vec<QuantifiedStep>, Incomplete> {
        self.certificate_with_budget(snapshot, MAX_OWNED_NODES, fact_nodes, control)
    }

    fn certificate_with_budget(
        &self,
        snapshot: &QuerySnapshot,
        nodes: usize,
        mut fact_nodes: u64,
        control: &CheckControl,
    ) -> Result<Vec<QuantifiedStep>, Incomplete> {
        control.poll().map_err(Incomplete::Stopped)?;
        let view = snapshot
            .original_view()
            .map_err(|_| Incomplete::Originals)?;
        let count = view
            .assertions()
            .len()
            .checked_add(view.assumptions().len())
            .and_then(|count| count.checked_add(self.lemmas.len()))
            .ok_or_else(|| memory_stop(control))?;
        let mut steps = Vec::new();
        reserve(&mut steps, count, control)?;
        for assertion in view.assertions() {
            let root = assertion.source.ok_or(Incomplete::Originals)?;
            let mut budget = ExpansionBudget::new(nodes);
            let claimed = fact_claim(&mut budget, &mut fact_nodes, |budget| {
                match assertion.root {
                    OriginalFormulaRef::Syntax(node) => original(&view, node, 0, control, budget),
                    OriginalFormulaRef::Ground(term) => ground(snapshot, term, 0, control, budget),
                }
            })?;
            steps.push(QuantifiedStep::Original(OriginalClaim { root, claimed }));
        }
        for assumption in view.assumptions() {
            let root = assumption.source.ok_or(Incomplete::Originals)?;
            let mut budget = ExpansionBudget::new(nodes);
            let claimed = fact_claim(&mut budget, &mut fact_nodes, |budget| {
                match assumption.root {
                    OriginalFormulaRef::Syntax(node) => original(&view, node, 0, control, budget),
                    OriginalFormulaRef::Ground(term) => ground(snapshot, term, 0, control, budget),
                }
            })?;
            steps.push(QuantifiedStep::Assumption(OriginalClaim { root, claimed }));
        }
        for (lemma, source) in self.lemmas.iter().zip(&self.sources) {
            let mut budget = ExpansionBudget::new(nodes);
            budget.node(control)?;
            let entry = &self.atoms[index(source.atom)];
            let quantified = ClaimNode::Forall {
                binders: claim_values(&entry.binders, control)?,
                body: Box::new(self.claim(&entry.body, 0, control, &mut budget)?),
            };
            // De Bruijn index order: index zero is the innermost variable.
            let vector = claim_arguments(
                source.tuple.iter().rev(),
                control,
                &mut budget,
                |term, budget| self.claim(term, 0, control, budget),
            )?;
            let claim = LemmaClaim {
                quantified,
                vector,
                clause: fact_claim(&mut budget, &mut fact_nodes, |budget| {
                    self.claim(lemma, 0, control, budget)
                })?,
            };
            steps.push(if source.skolem {
                QuantifiedStep::SkolemLemma(claim)
            } else {
                QuantifiedStep::InstanceLemma(claim)
            });
        }
        Ok(steps)
    }

    /// The universal claim of `atom`.
    pub(crate) fn atom_claim(
        &self,
        atom: super::AtomId,
        control: &CheckControl,
    ) -> Result<ClaimNode, Incomplete> {
        self.claim(
            &Formula::Atom(atom),
            0,
            control,
            &mut ExpansionBudget::new(MAX_OWNED_NODES),
        )
    }

    /// A formula of the lowering as a claim, each atom written as its universal.
    fn claim(
        &self,
        formula: &Formula,
        depth: usize,
        control: &CheckControl,
        budget: &mut ExpansionBudget,
    ) -> Result<ClaimNode, Incomplete> {
        budget.node(control)?;
        if depth > MAX_DEPTH {
            return Err(Incomplete::Depth);
        }
        Ok(match formula {
            Formula::Ground {
                operator,
                sort,
                arguments,
            } => ClaimNode::Ground {
                operator: *operator,
                sort: *sort,
                arguments: claim_arguments(
                    arguments.iter(),
                    control,
                    budget,
                    |argument, budget| self.claim(argument, depth + 1, control, budget),
                )?,
            },
            Formula::Bound { index, sort } => ClaimNode::Bound {
                index: *index,
                sort: *sort,
            },
            Formula::Forall { binders, body } => ClaimNode::Forall {
                binders: claim_values(binders, control)?,
                body: Box::new(self.claim(body, depth + 1, control, budget)?),
            },
            Formula::Witness { symbol, sort } => ClaimNode::Fresh {
                symbol: FreshSymbol(*symbol),
                sort: *sort,
                arguments: Box::new([]),
            },
            Formula::Atom(atom) => {
                let entry = &self.atoms[index(*atom)];
                ClaimNode::Forall {
                    binders: claim_values(&entry.binders, control)?,
                    body: Box::new(self.claim(&entry.body, depth + 1, control, budget)?),
                }
            }
        })
    }
}

fn fact_claim(
    budget: &mut ExpansionBudget,
    fact_nodes: &mut u64,
    claim: impl FnOnce(&mut ExpansionBudget) -> Result<ClaimNode, Incomplete>,
) -> Result<ClaimNode, Incomplete> {
    let available = budget
        .remaining
        .min(usize::try_from(*fact_nodes).unwrap_or(usize::MAX));
    let mut bounded = ExpansionBudget::new(available);
    if *fact_nodes <= budget.remaining as u64 {
        // A consumer's translation limit must not trigger memory recovery.
        bounded.refusal = super::ExpansionRefusal::Originals;
    }
    let claimed = claim(&mut bounded)?;
    let used = available - bounded.remaining;
    budget.remaining -= used;
    *fact_nodes -= used as u64;
    Ok(claimed)
}

fn boxed_values<T>(values: Vec<T>, control: &CheckControl) -> Result<Box<[T]>, Incomplete> {
    control.poll().map_err(Incomplete::Stopped)?;
    // Boxing must not shrink through an infallible allocation.
    if std::mem::size_of::<T>() != 0 && values.capacity() != values.len() {
        return Err(memory_stop(control));
    }
    Ok(values.into_boxed_slice())
}

fn claim_values<T: Copy>(values: &[T], control: &CheckControl) -> Result<Box<[T]>, Incomplete> {
    let mut copied = Vec::new();
    reserve(&mut copied, values.len(), control)?;
    for &value in values {
        control.poll().map_err(Incomplete::Stopped)?;
        copied.push(value);
    }
    boxed_values(copied, control)
}

fn claim_arguments<T>(
    arguments: impl ExactSizeIterator<Item = T>,
    control: &CheckControl,
    budget: &mut ExpansionBudget,
    mut claim: impl FnMut(T, &mut ExpansionBudget) -> Result<ClaimNode, Incomplete>,
) -> Result<Box<[ClaimNode]>, Incomplete> {
    budget.children(arguments.len(), control)?;
    let mut claimed = Vec::new();
    reserve(&mut claimed, arguments.len(), control)?;
    for argument in arguments {
        claimed.push(claim(argument, budget)?);
    }
    boxed_values(claimed, control)
}

/// An original node exactly as captured, existentials included.
fn original(
    view: &OriginalQueryView<'_>,
    node: OriginalNodeId,
    depth: usize,
    control: &CheckControl,
    budget: &mut ExpansionBudget,
) -> Result<ClaimNode, Incomplete> {
    budget.node(control)?;
    if depth > MAX_DEPTH {
        return Err(Incomplete::Depth);
    }
    let node = view.node(node).map_err(|_| Incomplete::Originals)?;
    let body = |budget: &mut ExpansionBudget| -> Result<Box<ClaimNode>, Incomplete> {
        let body = node.arguments.first().ok_or(Incomplete::Originals)?;
        Ok(Box::new(original(view, *body, depth + 1, control, budget)?))
    };
    Ok(match node.kind {
        OriginalKind::Ground(operator) => ClaimNode::Ground {
            operator,
            sort: node.sort,
            arguments: claim_arguments(
                node.arguments.iter(),
                control,
                budget,
                |&argument, budget| original(view, argument, depth + 1, control, budget),
            )?,
        },
        OriginalKind::Bound(index) => ClaimNode::Bound {
            index,
            sort: node.sort,
        },
        OriginalKind::Forall => ClaimNode::Forall {
            binders: claim_values(node.binders, control)?,
            body: body(budget)?,
        },
        OriginalKind::Exists => ClaimNode::Exists {
            binders: claim_values(node.binders, control)?,
            body: body(budget)?,
        },
    })
}

/// A captured ground term as a claim.
fn ground(
    snapshot: &QuerySnapshot,
    term: Term,
    depth: usize,
    control: &CheckControl,
    budget: &mut ExpansionBudget,
) -> Result<ClaimNode, Incomplete> {
    budget.node(control)?;
    if depth > MAX_DEPTH {
        return Err(Incomplete::Depth);
    }
    let table = snapshot.term_table();
    let id = table.find(term).ok_or(Incomplete::Originals)?;
    let node = table.node(id);
    Ok(ClaimNode::Ground {
        operator: node.operator,
        sort: node.sort,
        arguments: claim_arguments(
            table.args(id).iter(),
            control,
            budget,
            |&argument, budget| {
                ground(
                    snapshot,
                    table.node(argument).term,
                    depth + 1,
                    control,
                    budget,
                )
            },
        )?,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::check_control::{ResourceKind, StopReason};
    use crate::engine::quantified::{check_refutation, LoopOutcome};
    use crate::query::quantified::smtlib_reader::read;
    use crate::query::CheckLimits;

    #[test]
    fn certificate_claim_limits_reset_between_originals() {
        let query = read("(set-logic UF)(assert false)(assert false)", false).unwrap();
        let lowering = Lowering::of_query(&query.snapshot).unwrap();
        let control = CheckControl::new(&CheckLimits::default());
        let steps = lowering
            .certificate_with_budget(&query.snapshot, 1, 2, &control)
            .unwrap();
        assert_eq!(steps.len(), 2);
        assert!(matches!(
            check_refutation(&query.snapshot, steps, &control),
            LoopOutcome::Unsat(_)
        ));
        let control = CheckControl::new(&CheckLimits::default());
        assert!(matches!(
            lowering.certificate_with_budget(&query.snapshot, 1, 1, &control),
            Err(Incomplete::Originals)
        ));
        assert_eq!(control.poll(), Ok(()));
    }

    #[test]
    fn certificate_claim_limits_reset_between_assumptions() {
        let mut session = crate::session::Session::new();
        let declaration = session.declare("p", &[], session.bool_sort()).unwrap();
        let atom = session.apply(declaration, &[]).unwrap();
        let no = session
            .construct(crate::term::Operator::Not, &[atom])
            .unwrap();
        let seed = session
            .prepare_query(&[atom, no], CheckLimits::default())
            .unwrap();
        let control = CheckControl::new(&CheckLimits::default());
        let snapshot = crate::query::quantified::QuantifiedFixtureBuilder::new(&seed)
            .unwrap()
            .finish(&control)
            .unwrap();
        let lowering = Lowering::of_query(&snapshot).unwrap();
        let steps = lowering
            .certificate_with_budget(&snapshot, 2, 3, &control)
            .unwrap();
        assert!(matches!(
            steps.as_slice(),
            [QuantifiedStep::Assumption(_), QuantifiedStep::Assumption(_)]
        ));
        assert!(matches!(
            check_refutation(&snapshot, steps, &control),
            LoopOutcome::Unsat(_)
        ));
        let control = CheckControl::new(&CheckLimits::default());
        assert!(matches!(
            lowering.certificate_with_budget(&snapshot, 2, 2, &control),
            Err(Incomplete::Originals)
        ));
        assert_eq!(control.poll(), Ok(()));
    }

    fn claim_nodes(claim: &ClaimNode) -> u64 {
        1 + match claim {
            ClaimNode::Ground { arguments, .. } | ClaimNode::Fresh { arguments, .. } => {
                arguments.iter().map(claim_nodes).sum()
            }
            ClaimNode::Forall { body, .. } | ClaimNode::Exists { body, .. } => claim_nodes(body),
            ClaimNode::Bound { .. } => 0,
        }
    }

    #[test]
    fn certificate_fact_allowance_excludes_lemma_evidence_and_keeps_quantified_bodies() {
        let query = read(
            include_str!("../../tests/fixtures/quantified-certification/check-instance-unsat.smt2"),
            false,
        )
        .unwrap();
        let mut lowering = Lowering::of_query(&query.snapshot).unwrap();
        let control = CheckControl::new(&CheckLimits::default());
        lowering.saturate(1, 10, &control).unwrap();
        let expected = lowering.certificate(&query.snapshot).unwrap();
        let facts = expected
            .iter()
            .map(|step| match step {
                QuantifiedStep::Original(claim) | QuantifiedStep::Assumption(claim) => {
                    claim_nodes(&claim.claimed)
                }
                QuantifiedStep::InstanceLemma(claim) | QuantifiedStep::SkolemLemma(claim) => {
                    claim_nodes(&claim.clause)
                }
                _ => unreachable!(),
            })
            .sum();
        let steps = lowering
            .certificate_with(&query.snapshot, facts, &control)
            .unwrap();
        assert_eq!(format!("{steps:?}"), format!("{expected:?}"));
        assert!(matches!(
            check_refutation(&query.snapshot, steps, &control),
            LoopOutcome::Unsat(_)
        ));
        let control = CheckControl::new(&CheckLimits::default());
        assert!(matches!(
            lowering.certificate_with(&query.snapshot, facts - 1, &control),
            Err(Incomplete::Originals)
        ));
        assert_eq!(control.poll(), Ok(()));
    }

    #[test]
    fn certificate_fact_limit_preserves_followup_checks() {
        let query = read(
            "(set-logic UF)(declare-fun p () Bool)(declare-fun q () Bool)(assert (and p q))(assert (not p))",
            false,
        )
        .unwrap();
        let lowering = Lowering::of_query(&query.snapshot).unwrap();
        let control = CheckControl::new(&CheckLimits::default());
        assert!(matches!(
            lowering.certificate_with(&query.snapshot, 1, &control),
            Err(Incomplete::Originals)
        ));
        assert_eq!(control.poll(), Ok(()));
        let steps = lowering
            .certificate_with(&query.snapshot, 1 << 34, &control)
            .unwrap();
        assert!(matches!(
            check_refutation(&query.snapshot, steps, &control),
            LoopOutcome::Unsat(_)
        ));
    }

    #[test]
    fn certificate_boxed_slices_refuse_shrinking_and_preserve_empty_values() {
        let control = CheckControl::new(&CheckLimits::default());
        let mut values = Vec::with_capacity(4);
        values.push(1_u32);
        assert!(matches!(
            boxed_values(values, &control),
            Err(Incomplete::Stopped(StopReason::ResourceExhausted(
                ResourceKind::Memory
            )))
        ));
        let control = CheckControl::new(&CheckLimits::default());
        assert_eq!(
            &*claim_values(&[1_u32, 2, 3], &control).unwrap(),
            &[1, 2, 3]
        );
        assert!(claim_values::<u32>(&[], &control).unwrap().is_empty());
        assert_eq!(claim_values(&[(), (), ()], &control).unwrap().len(), 3);
        let mut values = Vec::<u64>::new();
        assert!(matches!(
            reserve(&mut values, usize::MAX, &control),
            Err(Incomplete::Stopped(StopReason::ResourceExhausted(
                ResourceKind::Memory
            )))
        ));
    }

    #[test]
    #[ignore = "requires a dedicated 1 GiB memory.max scope"]
    fn certificate_assembly_stops_at_cgroup_memory_pressure() {
        let arguments = " (p x)".repeat(2048);
        let query = read(&format!("(set-logic UF)(declare-sort U 0)(declare-fun p (U) Bool)(assert (forall ((x U)) (and {arguments})))"), false).unwrap();
        let mut lowering = Lowering::of_query(&query.snapshot).unwrap();
        for _ in 0..16_384 {
            lowering.lemmas.push(Formula::Atom(super::super::AtomId(0)));
            lowering.sources.push(super::super::LemmaSource {
                atom: super::super::AtomId(0),
                tuple: Box::new([]),
                skolem: false,
            });
        }
        let governor =
            crate::__runtime::MemoryGovernor::from_proc(std::path::Path::new("/proc/self"))
                .unwrap();
        let control =
            CheckControl::with_runtime(&CheckLimits::default(), Some(governor.resources()));
        assert_eq!(control.poll(), Ok(()));
        assert!(matches!(
            lowering.certificate_with(&query.snapshot, 1 << 34, &control),
            Err(Incomplete::Stopped(StopReason::ResourceExhausted(
                ResourceKind::Memory
            )))
        ));
        assert_eq!(
            control.poll(),
            Err(StopReason::ResourceExhausted(ResourceKind::Memory))
        );
    }

    #[test]
    fn certificate_budget_preserves_small_refutation_and_stops_expansion() {
        let query = read(
            include_str!("../../tests/fixtures/quantified-certification/check-instance-unsat.smt2"),
            false,
        )
        .unwrap();
        let control = CheckControl::new(&CheckLimits::default());
        let mut lowering = Lowering::of_query(&query.snapshot).unwrap();
        lowering.saturate(1, 10, &control).unwrap();
        let steps = lowering
            .certificate_with(&query.snapshot, 1 << 34, &control)
            .unwrap();
        assert!(matches!(
            check_refutation(&query.snapshot, steps, &control),
            LoopOutcome::Unsat(_)
        ));
        let reason = StopReason::ResourceExhausted(ResourceKind::Memory);
        for nodes in [0, 1] {
            let control = CheckControl::new(&CheckLimits::default());
            assert!(
                matches!(lowering.certificate_with_budget(&query.snapshot, nodes, 1 << 34, &control), Err(Incomplete::Stopped(actual)) if actual == reason)
            );
            assert_eq!(control.poll(), Err(reason));
        }
    }
}
