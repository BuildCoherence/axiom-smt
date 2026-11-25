use std::cell::RefCell;
use std::collections::VecDeque;
use std::rc::Rc;

use super::plugin::{ExplanationKey, PluginId};
use crate::engine::lit::Lit;

#[derive(Debug, Eq, PartialEq)]
pub(crate) struct Binding {
    pub(crate) plugin: PluginId,
    pub(crate) reason: ExplanationKey,
    clause: Vec<Lit>,
}

impl Binding {
    pub(crate) fn new(plugin: PluginId, reason: ExplanationKey, clause: Vec<Lit>) -> Rc<Self> {
        Rc::new(Self {
            plugin,
            reason,
            clause,
        })
    }

    pub(crate) fn matches(&self, plugin: PluginId, reason: ExplanationKey, clause: &[Lit]) -> bool {
        self.plugin == plugin && self.reason == reason && self.matches_clause(clause)
    }

    fn matches_clause(&self, clause: &[Lit]) -> bool {
        let mut original = self.clause.clone();
        let mut consumed = clause.to_vec();
        original.sort_unstable();
        consumed.sort_unstable();
        original == consumed
    }
}

#[derive(Default)]
pub(super) struct Bindings {
    active: RefCell<Option<Rc<Binding>>>,
    lemmas: RefCell<VecDeque<Rc<Binding>>>,
}

impl Bindings {
    pub(super) fn begin_callback(&self) {
        self.clear_active();
        self.lemmas.borrow_mut().clear();
    }

    pub(super) fn clear_active(&self) {
        self.active.borrow_mut().take();
    }

    pub(super) fn capture(&self, plugin: PluginId, reason: ExplanationKey, clause: Vec<Lit>) {
        *self.active.borrow_mut() = Some(Binding::new(plugin, reason, clause));
    }

    pub(super) fn lemma(&self, plugin: PluginId, reason: ExplanationKey, clause: &[Lit]) {
        self.lemmas
            .borrow_mut()
            .push_back(Binding::new(plugin, reason, clause.to_vec()));
    }

    pub(super) fn resolve(&self, clause: &[Lit]) -> Option<Rc<Binding>> {
        if let Some(binding) = self
            .active
            .borrow()
            .as_ref()
            .filter(|b| b.matches_clause(clause))
        {
            return Some(binding.clone());
        }
        let mut lemmas = self.lemmas.borrow_mut();
        if !lemmas.front()?.matches_clause(clause) {
            return None;
        }
        let binding = lemmas.pop_front()?;
        *self.active.borrow_mut() = Some(binding.clone());
        Some(binding)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::engine::lit::Var;

    #[test]
    fn causal_binding_preserves_key_across_cached_clause_permutations() {
        let bindings = Bindings::default();
        let clause = vec![Var(0).pos(), Var(1).neg()];
        bindings.capture(PluginId::new(2), ExplanationKey(7), clause.clone());
        let mut reversed = clause.clone();
        reversed.reverse();
        let binding = bindings.resolve(&reversed).unwrap();
        assert!(binding.matches(PluginId::new(2), ExplanationKey(7), &reversed));
        assert!(!binding.matches(PluginId::new(2), ExplanationKey(8), &clause));
        assert!(Rc::ptr_eq(&binding, &bindings.resolve(&clause).unwrap()));
    }

    #[test]
    fn causal_binding_refuses_missing_foreign_signed_or_repeated_literals() {
        let bindings = Bindings::default();
        let clause = vec![Var(0).pos(), Var(1).neg()];
        assert!(bindings.resolve(&clause).is_none());
        bindings.capture(PluginId::new(2), ExplanationKey(7), clause.clone());
        let binding = bindings.resolve(&clause).unwrap();
        assert!(!binding.matches(PluginId::EUF, ExplanationKey(7), &clause));
        assert!(bindings.resolve(&[!clause[0], clause[1]]).is_none());
        assert!(bindings
            .resolve(&[clause[0], clause[1], clause[1]])
            .is_none());
    }

    #[test]
    fn causal_lemma_queue_preserves_submission_key_and_callback_scope() {
        let bindings = Bindings::default();
        let clause = vec![Var(0).pos(), Var(1).neg()];
        bindings.lemma(PluginId::new(2), ExplanationKey(7), &clause);
        bindings.lemma(PluginId::new(2), ExplanationKey(8), &[Var(2).pos()]);
        assert!(bindings.resolve(&[Var(2).pos()]).is_none());
        assert_eq!(bindings.resolve(&clause).unwrap().reason, ExplanationKey(7));
        assert_eq!(
            bindings.resolve(&[Var(2).pos()]).unwrap().reason,
            ExplanationKey(8)
        );
        bindings.begin_callback();
        assert!(bindings.resolve(&clause).is_none());
        assert!(bindings.resolve(&[Var(2).pos()]).is_none());
    }
}
