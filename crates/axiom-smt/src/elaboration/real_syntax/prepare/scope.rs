use std::collections::HashMap;
use std::sync::Arc;

type LocalBinding = (usize, usize);

/// The let and parameter binders in scope, innermost first by name.
#[derive(Default)]
pub(in super::super) struct LocalEnv {
    innermost: HashMap<Arc<str>, LocalBinding>,
    bindings: Vec<(Arc<str>, Option<LocalBinding>)>,
    pub(super) quantifier_depth: usize,
}
impl LocalEnv {
    pub(super) fn binding_index(&self, name: &str) -> Option<usize> {
        self.bindings
            .iter()
            .rposition(|(bound, _)| bound.as_ref() == name)
    }
    pub(super) fn depth(&self) -> usize {
        self.bindings.len()
    }
    pub(in super::super) fn get(&self, name: &str) -> Option<usize> {
        self.innermost.get(name).map(|&(node, _)| node)
    }
    pub(super) fn quantified_binding(&self, name: &str) -> Option<LocalBinding> {
        self.innermost.get(name).copied()
    }
    pub(in super::super) fn push(&mut self, name: Arc<str>, node: usize) {
        let shadowed = self
            .innermost
            .insert(name.clone(), (node, self.quantifier_depth));
        self.bindings.push((name, shadowed));
    }
    fn pop(&mut self) {
        let (name, shadowed) = self.bindings.pop().expect("active binder");
        match shadowed {
            Some(node) => self.innermost.insert(name, node),
            None => self.innermost.remove(&name),
        };
    }
    pub(in super::super) fn pop_count(&mut self, count: usize) {
        for _ in 0..count {
            self.pop();
        }
    }
}
