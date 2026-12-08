use crate::term::Sort;

use super::super::euf::NodeId;
use super::super::hash::FxHashMap;
use super::super::ir::{AtomId, AtomKind, IrId};
use super::super::lit::{LBool, Lit, Var};
use super::{CallbackError, ClauseGuard, TheoryCtx};

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(crate) struct PluginId(u16);

impl PluginId {
    pub(crate) const EUF: Self = Self(0);

    pub(crate) const fn new(id: u16) -> Self {
        Self(id)
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum ENodeRole {
    Uf,
    Array,
    Datatype,
    Shared,
    PluginPrivate(PluginId),
}

impl ENodeRole {
    pub(super) fn enters_egraph(self) -> bool {
        !matches!(self, Self::PluginPrivate(_))
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum HubError {
    AtomIdentityConflict(AtomId),
    LocalAtomIdentityConflict(Lit),
    TermIdentityConflict(IrId),
    UnknownAtom(AtomId),
    UnknownTerm(IrId),
    UnknownPlugin(PluginId),
    DuplicatePlugin(PluginId),
    UnsupportedENodeRole(ENodeRole),
    ValueSortMismatch {
        term: IrId,
        expected: Sort,
        actual: Sort,
    },
    ValueConflict(IrId),
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct AtomView {
    pub(crate) id: AtomId,
    pub(crate) kind: AtomKind,
    pub(crate) lit: Lit,
    pub(crate) owner: PluginId,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct SharedTermView {
    pub(crate) id: IrId,
    pub(crate) sort: Sort,
    pub(crate) node: NodeId,
    pub(crate) role: ENodeRole,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum AtomInterest {
    None,
    Observe,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum CheckEffort {
    Standard,
    Full,
    Final,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum IncompleteKind {
    NoProgress,
    #[cfg(test)]
    MockBound,
    DatatypeStopped(crate::check_control::StopReason),
    DatatypeUnresolvedSplit,
    LraStopped(crate::check_control::StopReason),
    LraDifferenceUnsupportedBound,
    LraDifferenceWorkBudget,
    LraPivotBudget {
        pivot_budget: usize,
    },
    RealMerge,
    RealDisequality,
    LraUnresolvedSplit,
    LiaBranchBudget {
        branch_budget: usize,
    },
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct HubIncompleteReason {
    pub(crate) plugin: PluginId,
    pub(crate) kind: IncompleteKind,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum PluginCheck {
    Done,
    Progress,
    Incomplete(IncompleteKind),
}

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(crate) struct ExplanationKey(pub(crate) u32);

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum MergeReason {
    Axiom,
    Literal(Lit),
    Congruence,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct MergeEvent {
    pub(crate) left: NodeId,
    pub(crate) right: NodeId,
    pub(crate) reason: MergeReason,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct DisequalityEvent {
    pub(crate) left: NodeId,
    pub(crate) right: NodeId,
    pub(crate) literal: Lit,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum EufEvent {
    Merge(MergeEvent),
    Disequality(DisequalityEvent),
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum TheoryValueKind {
    Bool(bool),
    EClass(NodeId),
    Real(crate::exact::ExactRational),
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct TheoryValue {
    pub(crate) sort: Sort,
    pub(crate) kind: TheoryValueKind,
}

pub(crate) struct PluginBuildCtx {
    plugin: PluginId,
    pub(super) arithmetic: Option<std::rc::Rc<super::lra::Input>>,
    pub(crate) shared_terms: Vec<SharedTermView>,
}

impl PluginBuildCtx {
    pub(super) fn new(plugin: PluginId) -> Self {
        Self {
            plugin,
            arithmetic: None,
            shared_terms: Vec::new(),
        }
    }

    pub(crate) fn plugin(&self) -> PluginId {
        self.plugin
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct PluginExplanation {
    plugin: PluginId,
    key: ExplanationKey,
}

#[derive(Default)]
pub(super) struct ExplanationStore {
    by_lit: FxHashMap<Lit, PluginExplanation>,
    pub(super) causal: super::causal::Bindings,
    conflicts: Vec<(PluginId, ExplanationKey, Vec<Lit>)>,
    /// The positions in `conflicts` of each owner and key, so a stored conflict is found without a scan.
    conflict_positions: FxHashMap<(PluginId, ExplanationKey), Vec<usize>>,
    pub(super) fresh_atoms: Vec<AtomView>,
    pub(super) arithmetic: Option<std::rc::Rc<super::lra::Input>>,
    pub(super) control: Option<std::rc::Rc<crate::check_control::CheckControl>>,
    trail: Vec<(Lit, Option<PluginExplanation>)>,
    level_marks: Vec<usize>,
}

impl ExplanationStore {
    #[cfg(test)]
    pub(super) fn levels(&self) -> usize {
        self.level_marks.len()
    }

    fn set(&mut self, lit: Lit, reason: Option<PluginExplanation>) {
        let previous = self.by_lit.get(&lit).copied();
        if previous == reason {
            return;
        }
        if !self.level_marks.is_empty() {
            self.trail.push((lit, previous));
        }
        match reason {
            Some(reason) => {
                self.by_lit.insert(lit, reason);
            }
            None => {
                self.by_lit.remove(&lit);
            }
        }
    }

    pub(super) fn clear_euf(&mut self, lit: Lit) {
        self.set(lit, None);
    }

    /// The stored conflict explanations, in emission order.
    pub(super) fn conflicts(&self) -> &[(PluginId, ExplanationKey, Vec<Lit>)] {
        &self.conflicts
    }

    /// Stores a conflict explanation; the store only grows.
    pub(super) fn record_conflict(
        &mut self,
        owner: PluginId,
        key: ExplanationKey,
        clause: Vec<Lit>,
    ) {
        self.conflict_positions
            .entry((owner, key))
            .or_default()
            .push(self.conflicts.len());
        self.conflicts.push((owner, key, clause));
    }

    /// Whether `owner` stored the conflict `clause` under `key`.
    pub(super) fn stores_conflict(
        &self,
        owner: PluginId,
        key: ExplanationKey,
        clause: &[Lit],
    ) -> bool {
        self.conflict_positions
            .get(&(owner, key))
            .is_some_and(|positions| {
                positions
                    .iter()
                    .any(|&position| self.conflicts[position].2 == clause)
            })
    }

    pub(super) fn get(&self, lit: Lit) -> Option<(PluginId, ExplanationKey)> {
        self.by_lit
            .get(&lit)
            .map(|reason| (reason.plugin, reason.key))
    }

    pub(super) fn push_level(&mut self) {
        self.level_marks.push(self.trail.len());
    }

    pub(super) fn pop_levels(&mut self, levels: u32) {
        assert!(
            levels as usize <= self.level_marks.len(),
            "popping {levels} explanation levels above level {}",
            self.level_marks.len()
        );
        if levels == 0 {
            return;
        }
        let keep = self.level_marks.len() - levels as usize;
        let trail = self.level_marks[keep];
        self.level_marks.truncate(keep);
        while self.trail.len() > trail {
            let (lit, previous) = self.trail.pop().expect("explanation trail above mark");
            match previous {
                Some(reason) => {
                    self.by_lit.insert(lit, reason);
                }
                None => {
                    self.by_lit.remove(&lit);
                }
            }
        }
    }
}

pub(crate) struct PluginCtx<'a, 'ctx> {
    plugin: PluginId,
    theory: &'a mut TheoryCtx<'ctx>,
    explanations: &'a mut ExplanationStore,
    progressed: bool,
    egraph: Option<&'a mut crate::engine::euf::Euf>,
    control: Option<std::rc::Rc<crate::check_control::CheckControl>>,
}

impl<'a, 'ctx> PluginCtx<'a, 'ctx> {
    pub(super) fn new(
        plugin: PluginId,
        theory: &'a mut TheoryCtx<'ctx>,
        explanations: &'a mut ExplanationStore,
    ) -> Self {
        Self {
            plugin,
            theory,
            explanations,
            progressed: false,
            egraph: None,
            control: None,
        }
    }

    pub(super) fn bind_egraph(&mut self, egraph: &'a mut crate::engine::euf::Euf) {
        self.egraph = Some(egraph);
    }
    pub(crate) fn root(&self, node: crate::engine::euf::NodeId) -> crate::engine::euf::NodeId {
        self.egraph
            .as_deref()
            .expect("owned egraph binding")
            .root(node)
    }
    pub(crate) fn explain_eq(
        &mut self,
        left: crate::engine::euf::NodeId,
        right: crate::engine::euf::NodeId,
        out: &mut Vec<Lit>,
    ) {
        self.egraph
            .as_deref_mut()
            .expect("owned egraph binding")
            .explain_equal_nodes(left, right, out);
    }

    pub(super) fn progressed(&self) -> bool {
        self.progressed
    }

    pub(super) fn bind_control(
        &mut self,
        control: Option<std::rc::Rc<crate::check_control::CheckControl>>,
    ) {
        self.control = control;
    }

    pub(crate) fn check_control(&self) -> &crate::check_control::CheckControl {
        self.control
            .as_deref()
            .expect("arithmetic check has caller control")
    }

    pub(crate) fn conflict_with_key(&mut self, key: ExplanationKey, clause: &[Lit]) {
        if self.in_conflict() {
            return;
        }
        let antecedents: Vec<_> = clause.iter().map(|lit| !*lit).collect();
        assert!(antecedents.iter().all(|lit| self.value(*lit).is_true()));
        self.explanations
            .record_conflict(self.plugin, key, clause.to_vec());
        self.explanations
            .causal
            .capture(self.plugin, key, clause.to_vec());
        self.conflict(&antecedents);
    }

    pub(super) fn take_fresh_atoms(&mut self) -> Vec<AtomView> {
        std::mem::take(&mut self.explanations.fresh_atoms)
    }

    pub(crate) fn bind_fresh_atom(&mut self, atom: AtomView) {
        assert_eq!(atom.owner, self.plugin);
        self.explanations.fresh_atoms.push(atom);
    }

    pub(crate) fn value(&self, lit: Lit) -> LBool {
        self.theory.value(lit)
    }

    pub(crate) fn level(&self) -> u32 {
        self.theory.level()
    }

    pub(crate) fn propagate(&mut self, lit: Lit, reason: ExplanationKey) {
        if self.value(lit).is_true() {
            return;
        }
        self.explanations.set(
            lit,
            Some(PluginExplanation {
                plugin: self.plugin,
                key: reason,
            }),
        );
        self.theory.propagate(lit);
        self.progressed = true;
    }

    pub(crate) fn conflict(&mut self, antecedents: &[Lit]) {
        let had_conflict = self.theory.in_conflict();
        self.theory.conflict(antecedents);
        self.progressed |= !had_conflict;
    }

    pub(crate) fn in_conflict(&self) -> bool {
        self.theory.in_conflict()
    }

    pub(crate) fn add_lemma(&mut self, clause: &[Lit]) {
        self.theory.add_lemma(clause);
        self.progressed = true;
    }

    pub(crate) fn global_guard(&self) -> Result<ClauseGuard, CallbackError> {
        self.theory.global_guard()
    }

    pub(crate) fn assumption_guard(&self, lit: Lit) -> Result<ClauseGuard, CallbackError> {
        self.theory.assumption_guard(lit)
    }

    pub(crate) fn new_atom(&mut self, guard: Option<ClauseGuard>) -> Result<Var, CallbackError> {
        let atom = self.theory.new_atom(guard)?;
        self.progressed = true;
        Ok(atom)
    }

    pub(crate) fn phase_hint(&mut self, lit: Lit) -> Result<(), CallbackError> {
        self.theory.phase_hint(lit)?;
        self.progressed = true;
        Ok(())
    }

    pub(crate) fn decision_hint(&mut self, lit: Lit) -> Result<(), CallbackError> {
        self.theory.decision_hint(lit)?;
        self.progressed = true;
        Ok(())
    }

    pub(crate) fn add_guarded_clause_with_key(
        &mut self,
        guard: Option<ClauseGuard>,
        clause: &[Lit],
        key: ExplanationKey,
    ) -> Result<(), CallbackError> {
        self.add_guarded_clause(guard, clause)?;
        self.explanations.causal.lemma(self.plugin, key, clause);
        Ok(())
    }

    pub(crate) fn add_guarded_clause(
        &mut self,
        guard: Option<ClauseGuard>,
        clause: &[Lit],
    ) -> Result<(), CallbackError> {
        self.theory.add_guarded_clause(guard, clause)?;
        self.progressed = true;
        Ok(())
    }

    pub(crate) fn reject_model(
        &mut self,
        guard: Option<ClauseGuard>,
        clause: &[Lit],
    ) -> Result<(), CallbackError> {
        self.theory.reject_model(guard, clause)?;
        self.progressed = true;
        Ok(())
    }
}

pub(crate) trait TheoryPlugin {
    fn id(&self) -> PluginId;

    fn internalize_atom(
        &mut self,
        atom: AtomView,
        cx: &mut PluginBuildCtx,
    ) -> Result<AtomInterest, HubError>;

    fn internalize_shared_term(
        &mut self,
        term: SharedTermView,
        cx: &mut PluginBuildCtx,
    ) -> Result<(), HubError>;

    fn assert_fact(&mut self, atom: AtomId, value: bool, cx: &mut PluginCtx<'_, '_>);

    fn on_merge(&mut self, event: MergeEvent, cx: &mut PluginCtx<'_, '_>);

    fn on_disequality(&mut self, event: DisequalityEvent, cx: &mut PluginCtx<'_, '_>);

    fn check(&mut self, effort: CheckEffort, cx: &mut PluginCtx<'_, '_>) -> PluginCheck;

    fn explain(&mut self, reason: ExplanationKey, out: &mut Vec<Lit>);

    fn value(&self, term: IrId) -> Option<TheoryValue>;

    fn push_level(&mut self);

    fn pop_levels(&mut self, levels: u32);
}

pub(super) enum PluginSlot {
    #[cfg(test)]
    Mock(Box<super::tests::MockPlugin>),
    Lra(Box<super::lra::LraPlugin>),
    Datatype(Box<crate::engine::datatype::plugin::DatatypePlugin>),
}

impl PluginSlot {
    pub(super) fn id(&self) -> PluginId {
        match self {
            #[cfg(test)]
            Self::Mock(plugin) => plugin.id(),
            Self::Lra(plugin) => plugin.id(),
            Self::Datatype(plugin) => plugin.id(),
        }
    }

    pub(super) fn internalize_atom(
        &mut self,
        atom: AtomView,
        cx: &mut PluginBuildCtx,
    ) -> Result<AtomInterest, HubError> {
        match self {
            #[cfg(test)]
            Self::Mock(plugin) => plugin.internalize_atom(atom, cx),
            Self::Lra(plugin) => plugin.internalize_atom(atom, cx),
            Self::Datatype(plugin) => plugin.internalize_atom(atom, cx),
        }
    }

    pub(super) fn internalize_shared_term(
        &mut self,
        term: SharedTermView,
        cx: &mut PluginBuildCtx,
    ) -> Result<(), HubError> {
        match self {
            #[cfg(test)]
            Self::Mock(plugin) => plugin.internalize_shared_term(term, cx),
            Self::Lra(plugin) => plugin.internalize_shared_term(term, cx),
            Self::Datatype(plugin) => plugin.internalize_shared_term(term, cx),
        }
    }

    pub(super) fn assert_fact(&mut self, atom: AtomId, value: bool, cx: &mut PluginCtx<'_, '_>) {
        match self {
            #[cfg(test)]
            Self::Mock(plugin) => plugin.assert_fact(atom, value, cx),
            Self::Lra(plugin) => plugin.assert_fact(atom, value, cx),
            Self::Datatype(plugin) => plugin.assert_fact(atom, value, cx),
        }
    }

    pub(super) fn on_merge(&mut self, event: MergeEvent, cx: &mut PluginCtx<'_, '_>) {
        match self {
            #[cfg(test)]
            Self::Mock(plugin) => plugin.on_merge(event, cx),
            Self::Lra(plugin) => plugin.on_merge(event, cx),
            Self::Datatype(plugin) => plugin.on_merge(event, cx),
        }
    }

    pub(super) fn on_disequality(&mut self, event: DisequalityEvent, cx: &mut PluginCtx<'_, '_>) {
        match self {
            #[cfg(test)]
            Self::Mock(plugin) => plugin.on_disequality(event, cx),
            Self::Lra(plugin) => plugin.on_disequality(event, cx),
            Self::Datatype(plugin) => plugin.on_disequality(event, cx),
        }
    }

    pub(super) fn check(&mut self, effort: CheckEffort, cx: &mut PluginCtx<'_, '_>) -> PluginCheck {
        match self {
            #[cfg(test)]
            Self::Mock(plugin) => plugin.check(effort, cx),
            Self::Lra(plugin) => plugin.check(effort, cx),
            Self::Datatype(plugin) => plugin.check(effort, cx),
        }
    }

    #[allow(
        clippy::ptr_arg,
        reason = "Plugins append explanation literals to the dispatch buffer."
    )]
    pub(super) fn explain(&mut self, reason: ExplanationKey, out: &mut Vec<Lit>) {
        match self {
            #[cfg(test)]
            Self::Mock(plugin) => plugin.explain(reason, out),
            Self::Lra(plugin) => plugin.explain(reason, out),
            Self::Datatype(plugin) => plugin.explain(reason, out),
        }
    }

    pub(super) fn value(&self, term: IrId) -> Option<TheoryValue> {
        match self {
            #[cfg(test)]
            Self::Mock(plugin) => plugin.value(term),
            Self::Lra(plugin) => plugin.value(term),
            Self::Datatype(plugin) => plugin.value(term),
        }
    }

    pub(super) fn push_level(&mut self) {
        match self {
            #[cfg(test)]
            Self::Mock(plugin) => plugin.push_level(),
            Self::Lra(plugin) => plugin.push_level(),
            Self::Datatype(plugin) => plugin.push_level(),
        }
    }

    pub(super) fn pop_levels(&mut self, levels: u32) {
        match self {
            #[cfg(test)]
            Self::Mock(plugin) => plugin.pop_levels(levels),
            Self::Lra(plugin) => plugin.pop_levels(levels),
            Self::Datatype(plugin) => plugin.pop_levels(levels),
        }
    }
}

impl PluginCtx<'_, '_> {
    pub(super) fn control_handle(&self) -> Option<std::rc::Rc<crate::check_control::CheckControl>> {
        self.control.clone()
    }
}
