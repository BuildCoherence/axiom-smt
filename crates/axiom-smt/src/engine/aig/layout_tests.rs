use super::*;
use crate::engine::hash::FxHasher;
use std::hash::{Hash, Hasher};
use std::mem::size_of;

#[test]
fn edge_storage_has_no_padding() {
    println!(
        "edge_bytes={} node_bytes={} hash_entry_bytes={}",
        size_of::<AigLit>(),
        size_of::<NodeKind>(),
        size_of::<((AigLit, AigLit), u32)>()
    );
    assert_eq!(size_of::<AigLit>(), size_of::<u32>() + size_of::<bool>());
}

#[test]
fn compact_edges_preserve_full_identities_polarities_and_order() {
    let mut edges = Vec::new();
    let mut expected = Vec::new();
    for node in [u32::MAX, MAX_LIT_VAR, 1, 0] {
        for negated in [true, false] {
            let edge = AigLit::of(node, negated);
            assert_eq!(edge.node(), node);
            assert_eq!(edge.negated(), negated);
            assert_eq!(edge.negate().node(), node);
            assert_eq!(edge.negate().negated(), !negated);
            assert_eq!(edge.is_constant(), node == 0);
            let mut actual_hash = FxHasher::default();
            let mut expected_hash = FxHasher::default();
            edge.hash(&mut actual_hash);
            (node, negated).hash(&mut expected_hash);
            assert_eq!(actual_hash.finish(), expected_hash.finish());
            edges.push(edge);
            expected.push((node, negated));
        }
    }
    edges.sort_unstable();
    expected.sort_unstable();
    assert_eq!(
        edges
            .into_iter()
            .map(|edge| (edge.node(), edge.negated()))
            .collect::<Vec<_>>(),
        expected
    );
}
