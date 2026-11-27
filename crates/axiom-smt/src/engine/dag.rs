//! Dense post-order view of one query's term DAG, shared by the engine's passes.

use std::sync::Arc;

use crate::check_control::{CheckControl, StopReason};
use crate::engine::ir::{IrId, IrIdList};
use crate::query::{CapturedTermView, QuerySnapshot, TermTable};
use crate::term::Operator;

use super::artifact::{
    ArtifactMeta, DeclaredPass, PassDiscipline, ProvenanceSet, SingleQueryKey, ValidityContext,
};

const POLL_INTERVAL: usize = 1 << 12;

pub(crate) type DagNode = CapturedTermView;

/// Terms reachable from the assertions and assumptions; every child precedes its parents.
/// Node ids are the snapshot's [`TermTable`] entries.
pub(crate) struct Dag {
    table: Arc<TermTable>,
    len: usize,
    ir_ids: IrIdList,
    booleans: Vec<bool>,
    flattened: Vec<bool>,
    /// The [`Dag::leaves`] of node `id` are `leaves[leaf_offsets[id]..leaf_offsets[id + 1]]`.
    leaf_offsets: Vec<u32>,
    leaves: Vec<u32>,
    pub(crate) assertions: Vec<u32>,
    assertion_provenance: Vec<ProvenanceSet>,
    assumption_metadata: Vec<ArtifactMeta>,
    single_query_key: Arc<SingleQueryKey>,
    /// `(atom, negated)` for each assumption, in order.
    pub(crate) assumptions: Vec<(u32, bool)>,
    /// `(term, atom)` for each assumption, in order.
    pub(crate) assumption_terms: Vec<(u32, u32)>,
}

impl DeclaredPass for Dag {
    const DISCIPLINE: PassDiscipline = PassDiscipline::Local;
}

const KIND_NONE: u8 = 0;
const KIND_AND: u8 = 1;
const KIND_OR: u8 = 2;
const KIND_OTHER: u8 = 3;

fn kind(operator: Operator) -> u8 {
    match operator {
        Operator::And => KIND_AND,
        Operator::Or => KIND_OR,
        _ => KIND_OTHER,
    }
}

impl Dag {
    pub(crate) fn build(
        snapshot: &QuerySnapshot,
        control: &CheckControl,
    ) -> Result<Self, StopReason> {
        let table = Arc::clone(snapshot.term_table());
        let len = table.query_len();
        let bool_sort = snapshot.bool_sort();
        let mut uses = vec![0; len];
        let mut kinds = Vec::with_capacity(len);
        let mut booleans = Vec::with_capacity(len);
        let ir_ids = snapshot
            .ir_query_ids()
            .expect("captured query term has an IR identity")
            .to_owned();
        let mut parent_kind = vec![KIND_NONE; len];
        for id in 0..len as u32 {
            if (id as usize).is_multiple_of(POLL_INTERVAL) {
                control.poll()?;
            }
            let node = table.node(id);
            let parent = kind(node.operator);
            kinds.push(parent);
            booleans.push(node.sort == bool_sort);
            for &child in table.args(id) {
                uses[child as usize] += 1;
                parent_kind[child as usize] = parent;
            }
        }
        let mut assertions = Vec::with_capacity(table.assertion_nodes().len());
        let mut assertion_provenance = Vec::with_capacity(table.assertion_nodes().len());
        for (assertion, &id) in snapshot.assertions().iter().zip(table.assertion_nodes()) {
            uses[id as usize] += 1;
            assertions.push(id);
            assertion_provenance.push(
                ProvenanceSet::for_snapshot([assertion.id], snapshot)
                    .expect("captured assertion has live provenance"),
            );
        }
        let mut assumptions = Vec::with_capacity(table.assumption_nodes().len());
        let mut assumption_terms = Vec::with_capacity(table.assumption_nodes().len());
        let mut assumption_metadata = Vec::with_capacity(table.assumption_nodes().len());
        let single_query_key = SingleQueryKey::for_snapshot(snapshot)
            .expect("captured query inputs have IR identities");
        for (ordinal, (assumption, &(term, atom))) in snapshot
            .assumptions()
            .iter()
            .zip(table.assumption_nodes())
            .enumerate()
        {
            uses[term as usize] += 1;
            uses[atom as usize] += 1;
            assumptions.push((atom, assumption.negated));
            assumption_terms.push((term, atom));
            assumption_metadata.push(
                ArtifactMeta::new(
                    PassDiscipline::SingleQuery,
                    ProvenanceSet::for_assumption(snapshot, ordinal)
                        .expect("captured assumption has an occurrence"),
                    ValidityContext::SingleQuery(single_query_key.clone()),
                )
                .expect("assumption metadata has exact query validity"),
            );
        }
        let mut flattened = Vec::with_capacity(len);
        let mut leaf_offsets = Vec::with_capacity(len + 1);
        let mut leaves = Vec::new();
        let mut pending = Vec::new();
        leaf_offsets.push(0);
        for id in 0..len {
            if id.is_multiple_of(POLL_INTERVAL) {
                control.poll()?;
            }
            let own = kinds[id];
            let junction = own == KIND_AND || own == KIND_OR;
            flattened.push(junction && uses[id] == 1 && parent_kind[id] == own);
            if junction && !flattened[id] {
                pending.push(id as u32);
                while let Some(current) = pending.pop() {
                    for &operand in table.args(current) {
                        if flattened[operand as usize] {
                            pending.push(operand);
                        } else {
                            leaves.push(operand);
                        }
                    }
                }
            }
            leaf_offsets.push(leaves.len() as u32);
        }
        Ok(Dag {
            table,
            len,
            ir_ids,
            booleans,
            flattened,
            leaf_offsets,
            leaves,
            assertions,
            assertion_provenance,
            assumption_metadata,
            single_query_key,
            assumptions,
            assumption_terms,
        })
    }

    #[inline]
    pub(crate) fn len(&self) -> usize {
        self.len
    }

    #[inline]
    pub(crate) fn node(&self, id: u32) -> DagNode {
        debug_assert!((id as usize) < self.len, "node outside the query DAG");
        self.table.node(id)
    }

    #[inline]
    pub(crate) fn ir_id(&self, id: u32) -> IrId {
        self.ir_ids.get(id as usize)
    }

    #[cfg(test)]
    fn ir_id_bytes(&self) -> usize {
        self.ir_ids.bytes()
    }

    #[inline]
    pub(crate) fn args(&self, id: u32) -> &[u32] {
        self.table.args(id)
    }

    /// Whether node `id` has sort `Bool`.
    #[inline]
    pub(crate) fn boolean(&self, id: u32) -> bool {
        self.booleans[id as usize]
    }

    /// An `and`/`or` whose only use is an operand of the same connective, inlined into it.
    #[inline]
    pub(crate) fn flattened(&self, id: u32) -> bool {
        self.flattened[id as usize]
    }

    /// Operands of an `and`/`or` that is not [`Dag::flattened`], after inlining its flattened
    /// operands, as a multiset in no particular order.
    #[inline]
    pub(crate) fn leaves(&self, id: u32) -> &[u32] {
        debug_assert!(!self.flattened(id), "leaves of an inlined junction");
        let id = id as usize;
        &self.leaves[self.leaf_offsets[id] as usize..self.leaf_offsets[id + 1] as usize]
    }

    pub(crate) fn assertion_provenance(&self, index: usize) -> &ProvenanceSet {
        &self.assertion_provenance[index]
    }

    pub(crate) fn assumption_metadata(&self, index: usize) -> &ArtifactMeta {
        &self.assumption_metadata[index]
    }

    pub(crate) fn single_query_key(&self) -> Arc<SingleQueryKey> {
        self.single_query_key.clone()
    }
}

#[cfg(test)]
pub(crate) mod tests {
    use super::*;
    use crate::command::execute;
    use crate::query::CheckLimits;
    use crate::reader::{ReadOutcome, SExprReader};
    use crate::session::Session;

    pub(crate) fn dag_of(script: &str) -> Dag {
        let mut session = Session::new();
        let mut reader = SExprReader::new("dag.smt2");
        reader.feed(script.as_bytes()).unwrap();
        reader.finish();
        while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
            execute(&mut session, form, CheckLimits::default()).unwrap();
        }
        let prepared = session
            .prepare_controlled_query(&[], CheckLimits::default())
            .unwrap();
        let (snapshot, control) = prepared.into_ready().unwrap();
        Dag::build(&snapshot, &control).unwrap()
    }

    #[test]
    fn children_precede_parents_and_shared_terms_appear_once() {
        let dag = dag_of(
            "(declare-sort U 0)(declare-fun f (U) U)(declare-const a U)\
             (assert (= (f a) a))(assert (not (= (f (f a)) (f a))))",
        );
        let mut terms = std::collections::HashSet::new();
        for id in 0..dag.len() as u32 {
            assert!(terms.insert(dag.node(id).term));
            assert!(dag.args(id).iter().all(|&child| child < id));
        }
        assert_eq!(dag.assertions.len(), 2);
    }

    #[test]
    fn ir_ids_follow_table_order_when_a_capture_reuses_arena_nodes() {
        let mut session = Session::new();
        let mut reader = SExprReader::new("dag.smt2");
        let mut orders = Vec::new();
        let mut stored = Vec::new();
        for script in [
            "(declare-const p Bool)(declare-const q Bool)(push 1)(assert q)",
            "(pop 1)(assert p)(assert q)",
        ] {
            reader.feed(script.as_bytes()).unwrap();
            while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
                execute(&mut session, form, CheckLimits::default()).unwrap();
            }
            let prepared = session
                .prepare_controlled_query(&[], CheckLimits::default())
                .unwrap();
            let (snapshot, control) = prepared.into_ready().unwrap();
            let dag = Dag::build(&snapshot, &control).unwrap();
            let ids: Vec<IrId> = (0..dag.len() as u32).map(|id| dag.ir_id(id)).collect();
            for (id, &ir) in ids.iter().enumerate() {
                assert_eq!(snapshot.ir_id(dag.node(id as u32).term), Some(ir));
            }
            orders.push(ids);
            stored.push(dag.ir_id_bytes());
        }
        // The second capture meets the new `p` before the reused `q`.
        assert_eq!(orders[1].len(), 2);
        assert_eq!(orders[1][1], orders[0][0]);
        assert!(orders[1][0] > orders[1][1]);
        assert_eq!(stored, [4, 8]);
    }

    #[test]
    fn a_node_holds_four_bytes_of_ir_identity() {
        let mut session = Session::new();
        let mut reader = SExprReader::new("dag.smt2");
        reader
            .feed(
                b"(declare-sort U 0)(declare-fun f (U) U)(declare-const a U)\
                  (assert (= (f a) a))(assert (not (= (f (f a)) (f a))))",
            )
            .unwrap();
        while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
            execute(&mut session, form, CheckLimits::default()).unwrap();
        }
        let prepared = session
            .prepare_controlled_query(&[], CheckLimits::default())
            .unwrap();
        let (snapshot, control) = prepared.into_ready().unwrap();
        let dag = Dag::build(&snapshot, &control).unwrap();
        assert!(dag.len() > 4);
        for id in 0..dag.len() as u32 {
            assert_eq!(snapshot.ir_id(dag.node(id).term), Some(dag.ir_id(id)));
        }
        assert_eq!(dag.ir_id_bytes(), 4 * dag.len());
    }

    #[test]
    fn single_use_same_connective_chains_flatten() {
        let dag = dag_of(
            "(declare-const p Bool)(declare-const q Bool)(declare-const r Bool)(declare-const s Bool)\
             (assert (or (or p q) (or r s)))(assert (or r s))",
        );
        let leaves = dag.leaves(dag.assertions[0]);
        // `(or p q)` is inlined; `(or r s)` is shared with the second assertion.
        assert_eq!(leaves.len(), 3);
        assert!(leaves
            .iter()
            .any(|&leaf| dag.node(leaf).operator == Operator::Or));
    }
}

#[cfg(test)]
impl Dag {
    pub(crate) fn same_for_test(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.table, &other.table)
            && self.len == other.len
            && self.ir_ids.len() == other.ir_ids.len()
            && (0..self.ir_ids.len()).all(|id| self.ir_ids.get(id) == other.ir_ids.get(id))
            && self.booleans == other.booleans
            && self.flattened == other.flattened
            && self.leaf_offsets == other.leaf_offsets
            && self.leaves == other.leaves
            && self.assertions == other.assertions
            && self.assertion_provenance == other.assertion_provenance
            && self.assumption_metadata == other.assumption_metadata
            && self.single_query_key == other.single_query_key
            && self.assumptions == other.assumptions
            && self.assumption_terms == other.assumption_terms
    }

    pub(crate) fn damage_for_test(&mut self, field: usize, foreign: &QuerySnapshot) {
        match field {
            0 => self.table = foreign.term_table().clone(),
            1 => self.len += 1,
            2 => {
                self.ir_ids = IrIdList::new(&vec![
                    foreign.ir_query_ids().unwrap().get(0);
                    self.ir_ids.len()
                ])
                .unwrap()
            }
            3 => self.booleans.push(false),
            4 => self.flattened.push(false),
            5 => self.leaf_offsets.push(999),
            6 => self.leaves.push(999),
            7 => self.assertions.push(999),
            8 => self.assertion_provenance.clear(),
            9 => self.assumption_metadata.push(
                ArtifactMeta::new(
                    PassDiscipline::Local,
                    ProvenanceSet::for_local_scaffolding(foreign),
                    ValidityContext::Local,
                )
                .unwrap(),
            ),
            10 => self.single_query_key = SingleQueryKey::for_snapshot(foreign).unwrap(),
            11 => self.assumptions.push((999, false)),
            12 => self.assumption_terms.push((999, 999)),
            13 => self.ir_ids.push(self.ir_ids.get(0)),
            _ => unreachable!(),
        }
    }
}

#[cfg(test)]
mod memo_comparison_tests {
    use super::*;

    #[test]
    fn query_dag_comparison_covers_every_cached_output() {
        use crate::{query::CheckLimits, session::Session};
        let prepare = |name: &str| {
            let mut session = Session::new();
            let declaration = session.declare(name, &[], session.bool_sort()).unwrap();
            let term = session.apply(declaration, &[]).unwrap();
            session.assert(term, None).unwrap();
            let prepared = session
                .prepare_controlled_query(&[], CheckLimits::default())
                .unwrap();
            let (snapshot, control) = prepared.into_ready().unwrap();
            (session, snapshot, control)
        };
        let (_session, snapshot, control) = prepare("p");
        let (_foreign_session, foreign, _) = prepare("z");
        let full = Dag::build(&snapshot, &control).unwrap();
        for field in 0..14 {
            let mut changed = Dag::build(&snapshot, &control).unwrap();
            assert!(changed.same_for_test(&full));
            changed.damage_for_test(field, &foreign);
            assert!(
                !changed.same_for_test(&full),
                "changed DAG field {field} was equal"
            );
        }
    }
}
