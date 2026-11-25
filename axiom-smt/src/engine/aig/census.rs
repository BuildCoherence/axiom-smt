use super::Aig;
use crate::engine::bv_compose::census;

impl Drop for Aig<'_> {
    fn drop(&mut self) {
        census::update(|counters| {
            counters.gates = self.gates.len();
            counters.aig_nodes = self.nodes.len().saturating_sub(1);
        });
    }
}

mod opportunity;
