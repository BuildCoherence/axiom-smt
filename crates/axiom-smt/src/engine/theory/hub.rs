use std::collections::hash_map::Entry;
use std::convert::Infallible;

use crate::term::Sort;

use super::super::euf::{Euf, EufStats, FuncId, NodeId};
use super::super::hash::FxHashMap;
use super::super::hash::FxHashSet;
use super::super::ir::{AtomId, AtomKind, IrId, LocalAtomKind};
use super::super::lit::{Lit, Var};
use super::plugin::{
    AtomInterest, AtomView, CheckEffort, ENodeRole, EufEvent, ExplanationStore, HubError,
    HubIncompleteReason, IncompleteKind, PluginBuildCtx, PluginCheck, PluginCtx, PluginId,
    PluginSlot, SharedTermView, TheoryValue, TheoryValueKind,
};
use super::{FinalCheck, Theory, TheoryCtx};

#[derive(Clone, Copy, Eq, PartialEq)]
struct AtomRecord {
    kind: AtomKind,
    lit: Lit,
    owner: PluginId,
}

#[derive(Clone, Copy)]
enum PagedForm {
    Boolean,
    Equality,
}

/// An `AtomRecord` whose kind names nodes of its atom's arena; `second` is zero for a
/// Boolean atom.
#[derive(Clone, Copy)]
struct PagedAtom {
    first: u32,
    second: u32,
    lit: Lit,
    owner: PluginId,
    form: PagedForm,
}

impl PagedAtom {
    fn new(id: AtomId, record: AtomRecord) -> Option<Self> {
        let (first, second, form) = match id.local_kind(record.kind)? {
            LocalAtomKind::Boolean(term) => (term, 0, PagedForm::Boolean),
            LocalAtomKind::Equality(left, right) => (left, right, PagedForm::Equality),
        };
        Some(Self {
            first,
            second,
            lit: record.lit,
            owner: record.owner,
            form,
        })
    }

    fn record(self, id: AtomId) -> AtomRecord {
        let kind = match self.form {
            PagedForm::Boolean => LocalAtomKind::Boolean(self.first),
            PagedForm::Equality => LocalAtomKind::Equality(self.first, self.second),
        };
        AtomRecord {
            kind: id.kind(kind),
            lit: self.lit,
            owner: self.owner,
        }
    }
}

type AtomPage = [Option<PagedAtom>; AtomTable::PAGE];

/// Atom records by identity. A record sits in a page by atom index when its atom is of the
/// first arena claimed, its kind names that arena's nodes, and its page is held or the next one;
/// every other record is in `spilled`. An atom has a record in at most one of the two.
#[derive(Default)]
struct AtomTable {
    first: Option<AtomId>,
    pages: Vec<Option<Box<AtomPage>>>,
    spilled: FxHashMap<AtomId, AtomRecord>,
}

impl AtomTable {
    const PAGE: usize = 64;

    fn paged(&self, id: AtomId) -> Option<AtomRecord> {
        let index = id.index() as usize;
        let page = self.pages.get(index / Self::PAGE)?.as_ref()?;
        Some(page[index % Self::PAGE]?.record(id))
    }

    fn get(&self, id: AtomId) -> Option<AtomRecord> {
        if self.first.is_some_and(|first| first.same_arena(id)) {
            if let Some(record) = self.paged(id) {
                return Some(record);
            }
        }
        if self.spilled.is_empty() {
            return None;
        }
        self.spilled.get(&id).copied()
    }

    /// The record `id` already had; `None` gives it `record`.
    ///
    /// Forced inline: with both claim modes compiled, an outlined copy adds a call to every
    /// atom claim on the equality-only path.
    #[inline(always)]
    fn get_or_insert(&mut self, id: AtomId, record: AtomRecord) -> Option<AtomRecord> {
        let first = *self.first.get_or_insert(id);
        if let Some(held) = self.get(id) {
            return Some(held);
        }
        // A sparse index (a plugin numbers its synthetic atoms down from the top of the arena)
        // spills, so the pages never grow past the atoms claimed.
        let dense = id.index() as usize / Self::PAGE <= self.pages.len();
        match PagedAtom::new(id, record).filter(|_| dense && first.same_arena(id)) {
            Some(paged) => {
                let index = id.index() as usize;
                let page = index / Self::PAGE;
                if self.pages.len() <= page {
                    self.pages.resize_with(page + 1, || None);
                }
                let page = self.pages[page].get_or_insert_with(|| Box::new([None; Self::PAGE]));
                page[index % Self::PAGE] = Some(paged);
            }
            None => {
                self.spilled.insert(id, record);
            }
        }
        None
    }

    #[cfg(test)]
    fn len(&self) -> usize {
        self.iter().count()
    }

    #[cfg(any(test, feature = "certify"))]
    fn iter(&self) -> impl Iterator<Item = (AtomId, AtomRecord)> + '_ {
        let paged = self.pages.iter().enumerate().flat_map(move |(at, page)| {
            page.iter()
                .flat_map(|page| page.iter())
                .enumerate()
                .filter_map(move |(slot, held)| {
                    let first = self.first.expect("a paged record follows a first claim");
                    let id = first.sibling((at * Self::PAGE + slot) as u32);
                    Some((id, (*held)?.record(id)))
                })
        });
        paged.chain(self.spilled.iter().map(|(&id, &record)| (id, record)))
    }

    #[cfg(test)]
    fn bytes(&self) -> usize {
        self.pages.capacity() * std::mem::size_of::<Option<Box<AtomPage>>>()
            + self.pages.iter().flatten().count() * std::mem::size_of::<AtomPage>()
            + self.spilled.capacity() * std::mem::size_of::<(AtomId, AtomRecord)>()
    }
}

#[derive(Clone)]
struct TermRecord {
    sort: Sort,
    node: NodeId,
    role: ENodeRole,
}

/// Sets of plugin slots by entry, `words` 64-bit words per entry (a theory-id bit set per term, as
/// cvc5's `TheoryIdSet`); an entry never written holds no slot.
struct PluginSets {
    words: usize,
    bits: Vec<u64>,
}

impl Default for PluginSets {
    fn default() -> Self {
        Self::new(0)
    }
}

impl PluginSets {
    fn new(slots: usize) -> Self {
        Self {
            words: slots.div_ceil(64).max(1),
            bits: Vec::new(),
        }
    }

    fn insert(&mut self, entry: usize, slot: usize) {
        let word = entry * self.words + slot / 64;
        if word >= self.bits.len() {
            self.bits.resize((entry + 1) * self.words, 0);
        }
        self.bits[word] |= 1 << (slot % 64);
    }

    fn contains(&self, entry: usize, slot: usize) -> bool {
        self.bits
            .get(entry * self.words + slot / 64)
            .is_some_and(|word| (word >> (slot % 64)) & 1 != 0)
    }

    fn is_empty_at(&self, entry: usize) -> bool {
        let start = entry * self.words;
        self.bits
            .get(start..start + self.words)
            .is_none_or(|words| words.iter().all(|&word| word == 0))
    }
}

/// An atom bound to a variable, with the entry of its observing plugins in `atom_observers`.
#[derive(Clone, Copy)]
struct LocalAtom {
    id: AtomId,
    observers: usize,
}

#[derive(Default)]
struct HubIdentities {
    atoms: AtomTable,
    terms: FxHashMap<IrId, TermRecord>,
    local_atoms: Vec<Vec<LocalAtom>>,
    local_count: usize,
    /// The plugins observing each local atom and each e-graph node, by plugin slot.
    atom_observers: PluginSets,
    node_observers: PluginSets,
    /// The observer pairs of the hashed routing these sets replace, which a test can route by.
    #[cfg(test)]
    reference_routing: bool,
    #[cfg(test)]
    reference_atom_observers: FxHashSet<(AtomId, PluginId)>,
    #[cfg(test)]
    reference_node_observers: FxHashSet<(NodeId, PluginId)>,
}

impl HubIdentities {
    fn claim_atom<const TRACK_LOCAL: bool>(
        &mut self,
        id: AtomId,
        kind: AtomKind,
        lit: Lit,
        owner: PluginId,
    ) -> Result<Lit, HubError> {
        let record = AtomRecord { kind, lit, owner };
        match self.atoms.get_or_insert(id, record) {
            Some(held) if held == record => Ok(lit),
            Some(_) => Err(HubError::AtomIdentityConflict(id)),
            None => {
                if TRACK_LOCAL {
                    if self.local_atoms.len() <= lit.var().index() {
                        self.local_atoms
                            .resize_with(lit.var().index() + 1, Vec::new);
                    }
                    self.local_atoms[lit.var().index()].push(LocalAtom {
                        id,
                        observers: self.local_count,
                    });
                    self.local_count += 1;
                }
                Ok(lit)
            }
        }
    }

    fn bind_term(
        &mut self,
        id: IrId,
        sort: Sort,
        node: NodeId,
        role: ENodeRole,
    ) -> Result<NodeId, HubError> {
        match self.terms.entry(id) {
            Entry::Occupied(entry) => {
                let record = entry.get();
                if record.sort == sort && record.node == node && record.role == role {
                    Ok(record.node)
                } else {
                    Err(HubError::TermIdentityConflict(id))
                }
            }
            Entry::Vacant(entry) => {
                entry.insert(TermRecord { sort, node, role });
                Ok(node)
            }
        }
    }
}

#[allow(
    dead_code,
    reason = "Observer routing serves combined theories; UfOnly bypasses plugin dispatch."
)]
impl HubIdentities {
    fn observe_atom(&mut self, id: AtomId, plugin: PluginId, slot: usize) -> Result<(), HubError> {
        let record = self.atoms.get(id).ok_or(HubError::UnknownAtom(id))?;
        if plugin != record.owner {
            #[cfg(test)]
            self.reference_atom_observers.insert((id, plugin));
            // An atom never bound to a variable here is never routed, so it needs no entry.
            if let Some(local) = self
                .local_atoms
                .get(record.lit.var().index())
                .and_then(|atoms| atoms.iter().find(|local| local.id == id))
            {
                self.atom_observers.insert(local.observers, slot);
            }
        }
        Ok(())
    }

    fn atom_view(&self, id: AtomId) -> Result<AtomView, HubError> {
        let record = self.atoms.get(id).ok_or(HubError::UnknownAtom(id))?;
        Ok(AtomView {
            id,
            kind: record.kind,
            lit: record.lit,
            owner: record.owner,
        })
    }

    fn observe_term(&mut self, id: IrId, plugin: PluginId, slot: usize) -> Result<(), HubError> {
        let record = self.terms.get(&id).ok_or(HubError::UnknownTerm(id))?;
        #[cfg(test)]
        self.reference_node_observers.insert((record.node, plugin));
        #[cfg(not(test))]
        let _ = plugin;
        self.node_observers.insert(record.node.0 as usize, slot);
        Ok(())
    }

    fn term_view(&self, id: IrId) -> Result<SharedTermView, HubError> {
        let record = self.terms.get(&id).ok_or(HubError::UnknownTerm(id))?;
        Ok(SharedTermView {
            id,
            sort: record.sort,
            node: record.node,
            role: record.role,
        })
    }

    fn observes_node(&self, plugin: PluginId, slot: usize, node: NodeId) -> bool {
        #[cfg(test)]
        if self.reference_routing {
            return self.reference_node_observers.contains(&(node, plugin));
        }
        #[cfg(not(test))]
        let _ = plugin;
        self.node_observers.contains(node.0 as usize, slot)
    }

    /// Whether no plugin observes either node of an event, so no plugin can receive it.
    fn event_unobserved(&self, left: NodeId, right: NodeId) -> bool {
        #[cfg(test)]
        if self.reference_routing {
            return false;
        }
        self.node_observers.is_empty_at(left.0 as usize)
            && self.node_observers.is_empty_at(right.0 as usize)
    }

    fn receives_atom(&self, plugin: PluginId, slot: usize, atom: LocalAtom) -> bool {
        self.atoms.get(atom.id).is_some_and(|record| {
            #[cfg(test)]
            if self.reference_routing {
                return record.owner == plugin
                    || self.reference_atom_observers.contains(&(atom.id, plugin));
            }
            record.owner == plugin || self.atom_observers.contains(atom.observers, slot)
        })
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum EufAtom {
    Equality(NodeId, NodeId),
    Boolean(NodeId),
}

pub(crate) struct UfOnly {
    egraph: Euf,
    euf_atoms: Vec<Option<EufAtom>>,
}

struct Combination {
    nodes: FxHashSet<NodeId>,
    congruences: FxHashSet<(NodeId, NodeId)>,
    known: FxHashSet<(u32, u32)>,
    pending: Vec<(NodeId, NodeId, Vec<Lit>)>,
    pause: std::rc::Rc<std::cell::Cell<bool>>,
}

pub(crate) struct Combined {
    combination: Option<Combination>,
    consumption_witnesses: std::rc::Rc<std::cell::RefCell<Vec<super::TheoryWitnessRecord>>>,
    egraph: Euf,
    euf_atoms: Vec<Option<EufAtom>>,
    plugins: Vec<PluginSlot>,
    explanations: ExplanationStore,
    events: Vec<EufEvent>,
    invalid_progress: Option<HubIncompleteReason>,
}

pub(crate) struct TheoryHub<M> {
    identities: HubIdentities,
    mode: M,
}

fn validate_role(role: ENodeRole) -> Result<(), HubError> {
    if role.enters_egraph() {
        Ok(())
    } else {
        Err(HubError::UnsupportedENodeRole(role))
    }
}

fn euf_atom_is_new(
    bindings: &[Option<EufAtom>],
    var: Var,
    atom: EufAtom,
) -> Result<bool, HubError> {
    let Some(previous) = bindings.get(var.index()).copied().flatten() else {
        return Ok(true);
    };
    if previous == atom {
        Ok(false)
    } else {
        Err(HubError::LocalAtomIdentityConflict(var.pos()))
    }
}

fn attach_euf_atom(egraph: &mut Euf, bindings: &mut Vec<Option<EufAtom>>, var: Var, atom: EufAtom) {
    if bindings.len() <= var.index() {
        bindings.resize(var.index() + 1, None);
    }
    debug_assert!(bindings[var.index()].is_none());
    match atom {
        EufAtom::Equality(left, right) => egraph.register_eq(var, left, right),
        EufAtom::Boolean(node) => egraph.register_bool(var, node),
    }
    bindings[var.index()] = Some(atom);
}

impl TheoryHub<UfOnly> {
    pub(crate) fn new_uf_only() -> Self {
        Self {
            identities: HubIdentities::default(),
            mode: UfOnly {
                egraph: Euf::new(),
                euf_atoms: Vec::new(),
            },
        }
    }

    #[inline]
    pub(crate) fn true_node(&self) -> NodeId {
        self.mode.egraph.true_node()
    }

    #[inline]
    pub(crate) fn false_node(&self) -> NodeId {
        self.mode.egraph.false_node()
    }

    pub(crate) fn intern_term(
        &mut self,
        id: IrId,
        sort: Sort,
        role: ENodeRole,
        func: FuncId,
        args: &[NodeId],
    ) -> Result<NodeId, HubError> {
        validate_role(role)?;
        match self.identities.terms.entry(id) {
            Entry::Occupied(entry) => {
                let record = entry.get();
                if record.sort == sort && record.role == role {
                    Ok(record.node)
                } else {
                    Err(HubError::TermIdentityConflict(id))
                }
            }
            Entry::Vacant(entry) => {
                let node = self.mode.egraph.app(func, args);
                entry.insert(TermRecord { sort, node, role });
                Ok(node)
            }
        }
    }

    pub(crate) fn bind_existing_term(
        &mut self,
        id: IrId,
        sort: Sort,
        role: ENodeRole,
        node: NodeId,
    ) -> Result<NodeId, HubError> {
        validate_role(role)?;
        self.identities.bind_term(id, sort, node, role)
    }

    pub(crate) fn claim_atom(
        &mut self,
        id: AtomId,
        kind: AtomKind,
        lit: Lit,
        owner: PluginId,
    ) -> Result<Lit, HubError> {
        self.identities.claim_atom::<false>(id, kind, lit, owner)
    }

    #[inline(always)]
    pub(crate) fn register_equality_atom(
        &mut self,
        id: AtomId,
        kind: AtomKind,
        lit: Lit,
        left: NodeId,
        right: NodeId,
    ) -> Result<Lit, HubError> {
        let atom = EufAtom::Equality(left, right);
        let is_new = euf_atom_is_new(&self.mode.euf_atoms, lit.var(), atom)?;
        self.identities
            .claim_atom::<false>(id, kind, lit, PluginId::EUF)?;
        if is_new {
            attach_euf_atom(
                &mut self.mode.egraph,
                &mut self.mode.euf_atoms,
                lit.var(),
                atom,
            );
        }
        Ok(lit)
    }

    pub(crate) fn register_boolean_atom(
        &mut self,
        id: AtomId,
        kind: AtomKind,
        lit: Lit,
        node: NodeId,
    ) -> Result<Lit, HubError> {
        let atom = EufAtom::Boolean(node);
        let is_new = euf_atom_is_new(&self.mode.euf_atoms, lit.var(), atom)?;
        self.identities
            .claim_atom::<false>(id, kind, lit, PluginId::EUF)?;
        if is_new {
            attach_euf_atom(
                &mut self.mode.egraph,
                &mut self.mode.euf_atoms,
                lit.var(),
                atom,
            );
        }
        Ok(lit)
    }

    pub(crate) fn boolean_node(&self, lit: Lit) -> Option<NodeId> {
        if lit.is_negated() {
            return None;
        }
        match self.mode.euf_atoms.get(lit.var().index())? {
            Some(EufAtom::Boolean(node)) => Some(*node),
            Some(EufAtom::Equality(_, _)) | None => None,
        }
    }

    #[cfg(any(test, feature = "certify"))]
    pub(crate) fn saved_disequalities(
        &self,
        control: &crate::check_control::CheckControl,
    ) -> Result<Vec<(u32, u32)>, crate::check_control::StopReason> {
        self.mode.egraph.saved_disequalities(control)
    }

    pub(crate) fn value(&self, term: IrId) -> Result<TheoryValue, HubError> {
        let record = self
            .identities
            .terms
            .get(&term)
            .ok_or(HubError::UnknownTerm(term))?;
        Ok(TheoryValue {
            sort: record.sort,
            kind: TheoryValueKind::EClass(self.mode.egraph.model_root(record.node)),
        })
    }

    pub(crate) fn validate_term_binding(
        &self,
        id: IrId,
        sort: Sort,
        role: ENodeRole,
        node: NodeId,
    ) -> Result<(), HubError> {
        let record = self
            .identities
            .terms
            .get(&id)
            .ok_or(HubError::UnknownTerm(id))?;
        if record.sort == sort && record.role == role && record.node == node {
            Ok(())
        } else {
            Err(HubError::TermIdentityConflict(id))
        }
    }

    #[cfg(test)]
    pub(crate) fn observe_bound_certificate_requests(
        &mut self,
    ) -> crate::engine::euf::BoundCertificateRequests {
        self.mode.egraph.observe_bound_certificate_requests()
    }

    pub(crate) fn clear_certificate_nodes(&mut self) {
        self.mode.egraph.clear_certificate_nodes();
    }

    #[cfg(test)]
    pub(crate) fn certificate_node_count_for_test(&self) -> usize {
        self.mode.egraph.certificate_node_count_for_test()
    }

    pub(crate) fn bind_certificate_node(&mut self, node: NodeId, term: crate::certify::QfUfNode) {
        self.mode.egraph.bind_certificate_node(node, term);
    }

    #[cfg(any(test, feature = "certify"))]
    pub(crate) fn certificate_node(&self, node: NodeId) -> Option<&crate::certify::QfUfNode> {
        self.mode.egraph.certificate_node(node)
    }

    #[inline]
    pub(crate) fn stats(&self) -> &EufStats {
        self.mode.egraph.stats()
    }

    #[cfg(test)]
    pub(crate) fn num_nodes(&self) -> u32 {
        self.mode.egraph.num_nodes()
    }

    pub(crate) fn atom_lit(&self, atom: AtomId) -> Option<Lit> {
        self.identities.atoms.get(atom).map(|record| record.lit)
    }

    #[cfg(any(test, feature = "certify"))]
    #[allow(dead_code, reason = "The checked retained search is fenced.")]
    pub(crate) fn producers_by_variable(&self) -> FxHashMap<Var, (AtomKind, Lit)> {
        let table = &self.identities.atoms;
        let mut producers = FxHashMap::default();
        if let Some(first) = table.first {
            for record in table
                .pages
                .iter()
                .flatten()
                .flat_map(|page| page.iter().flatten())
            {
                let kind = match record.form {
                    PagedForm::Boolean => LocalAtomKind::Boolean(record.first),
                    PagedForm::Equality => LocalAtomKind::Equality(record.first, record.second),
                };
                producers
                    .entry(record.lit.var())
                    .or_insert((false, first.kind(kind), record.lit));
            }
        }
        let key = |kind| match kind {
            AtomKind::Boolean(term) => (0, term, term),
            AtomKind::Equality(left, right) => (1, left, right),
        };
        for record in table.spilled.values() {
            let selected =
                producers
                    .entry(record.lit.var())
                    .or_insert((true, record.kind, record.lit));
            if selected.0 && key(record.kind) < key(selected.1) {
                *selected = (true, record.kind, record.lit);
            }
        }
        producers
            .into_iter()
            .map(|(variable, (_, kind, literal))| (variable, (kind, literal)))
            .collect()
    }

    #[cfg(test)]
    pub(crate) fn producer_for_variable(&self, variable: Var) -> Option<(AtomKind, Lit)> {
        let table = &self.identities.atoms;
        for record in table
            .pages
            .iter()
            .flatten()
            .flat_map(|page| page.iter().flatten())
        {
            if record.lit.var() == variable {
                let kind = match record.form {
                    PagedForm::Boolean => LocalAtomKind::Boolean(record.first),
                    PagedForm::Equality => LocalAtomKind::Equality(record.first, record.second),
                };
                return Some((table.first?.kind(kind), record.lit));
            }
        }
        table
            .spilled
            .iter()
            .filter(|(_, record)| record.lit.var() == variable)
            .min_by_key(|(_, record)| match record.kind {
                AtomKind::Boolean(term) => (0, term, term),
                AtomKind::Equality(left, right) => (1, left, right),
            })
            .map(|(_, record)| (record.kind, record.lit))
    }

    #[cfg(any(test, all(feature = "certify", debug_assertions)))]
    pub(crate) fn atom_kinds_for_variable(&self, variable: Var) -> Vec<AtomKind> {
        self.identities
            .atoms
            .iter()
            .filter_map(|(_, record)| (record.lit.var() == variable).then_some(record.kind))
            .collect()
    }

    /// The `variable -> atom kinds` records naming the candidate variables, built in one pass
    /// over the atom table.
    #[cfg(any(test, feature = "certify"))]
    pub(crate) fn atom_kinds_by_variable(
        &self,
        variables: &FxHashSet<Var>,
    ) -> FxHashMap<Var, Vec<AtomKind>> {
        let mut by_variable: FxHashMap<Var, Vec<AtomKind>> = FxHashMap::default();
        for (_, record) in self.identities.atoms.iter() {
            if variables.contains(&record.lit.var()) {
                by_variable
                    .entry(record.lit.var())
                    .or_default()
                    .push(record.kind);
            }
        }
        by_variable
    }

    #[cfg(any(test, all(feature = "certify", debug_assertions)))]
    pub(crate) fn can_retire_atom_variable(&self, variable: Var) -> bool {
        self.mode
            .euf_atoms
            .get(variable.index())
            .is_some_and(Option::is_some)
            && self.mode.egraph.can_retire_atom(variable)
    }

    /// Answer `can_retire_atom_variable` for every candidate on the engine's one-scan answer plus
    /// the per-candidate `euf_atoms` lookup.
    #[cfg(any(test, feature = "certify"))]
    pub(crate) fn can_retire_atom_variables(&self, variables: &[Var]) -> Vec<bool> {
        let euf = self.mode.egraph.can_retire_atoms(variables);
        let answers: Vec<bool> = variables
            .iter()
            .enumerate()
            .map(|(index, &variable)| {
                self.mode
                    .euf_atoms
                    .get(variable.index())
                    .is_some_and(Option::is_some)
                    && euf[index]
            })
            .collect();
        #[cfg(debug_assertions)]
        for (variable, &answer) in variables.iter().zip(&answers) {
            assert_eq!(
                answer,
                self.can_retire_atom_variable(*variable),
                "one-scan can_retire_atom_variables diverges from can_retire_atom_variable",
            );
        }
        answers
    }

    /// Retire every candidate that `can_retire_atom_variables` answered, all-or-nothing: if any
    /// candidate is refused, return without changing anything; otherwise one engine batch
    /// retirement, one identity-table pass (the page clear and `spilled`) and
    /// the per-candidate `euf_atoms` and `local_atoms` clearing.
    #[cfg(any(test, feature = "certify"))]
    pub(crate) fn retire_atom_variables(&mut self, variables: &[Var]) -> bool {
        let answers = self.can_retire_atom_variables(variables);
        if answers.iter().any(|&answer| !answer) {
            return false;
        }
        if !self.mode.egraph.retire_atoms(variables) {
            return false;
        }
        let retiring: FxHashSet<Var> = variables.iter().copied().collect();
        let table = &mut self.identities.atoms;
        for record in table
            .pages
            .iter_mut()
            .flatten()
            .flat_map(|page| page.iter_mut())
        {
            if record.is_some_and(|record| retiring.contains(&record.lit.var())) {
                *record = None;
            }
        }
        table
            .spilled
            .retain(|_, record| !retiring.contains(&record.lit.var()));
        #[cfg(test)]
        self.identities
            .reference_atom_observers
            .retain(|(atom, _)| table.get(*atom).is_some());
        for &variable in variables {
            if let Some(atoms) = self.identities.local_atoms.get_mut(variable.index()) {
                atoms.clear();
            }
            self.mode.euf_atoms[variable.index()] = None;
        }
        true
    }

    #[cfg(test)]
    pub(crate) fn inject_atom_retirement_state_for_test(&mut self, variable: Var, field: u8) {
        if field == 21 {
            self.mode.euf_atoms[variable.index()] = None;
            return;
        }
        self.mode
            .egraph
            .inject_atom_retirement_state_for_test(variable, field);
    }

    #[cfg(test)]
    pub(crate) fn certificate_atom_node_for_test(&self, variable: Var) -> NodeId {
        self.mode.egraph.var_atom_node(variable)
    }

    #[cfg(test)]
    pub(crate) fn atom_bindings(&self) -> impl Iterator<Item = (AtomId, Lit)> + '_ {
        self.identities
            .atoms
            .iter()
            .map(|(atom, record)| (atom, record.lit))
    }

    #[cfg(test)]
    pub(crate) fn local_atoms(&self, var: Var) -> Vec<AtomId> {
        self.identities
            .atoms
            .iter()
            .filter_map(|(atom, record)| (record.lit.var() == var).then_some(atom))
            .collect()
    }

    #[cfg(any(test, feature = "certify"))]
    pub(crate) fn term_node(&self, term: IrId) -> Option<NodeId> {
        self.identities.terms.get(&term).map(|record| record.node)
    }

    #[cfg(test)]
    pub(crate) fn omit_term_for_test(&mut self, term: IrId) {
        self.identities.terms.remove(&term);
    }

    #[cfg(test)]
    pub(crate) fn omit_atoms_for_test(&mut self) {
        self.identities.atoms = AtomTable::default();
    }

    #[cfg(test)]
    pub(crate) fn reverse_atom_for_test(&mut self, atom: AtomId) {
        let table = &mut self.identities.atoms;
        if table.first.is_some_and(|first| first.same_arena(atom)) {
            let index = atom.index() as usize;
            if let Some(record) = table
                .pages
                .get_mut(index / AtomTable::PAGE)
                .and_then(Option::as_mut)
                .and_then(|page| page[index % AtomTable::PAGE].as_mut())
            {
                record.lit = !record.lit;
                return;
            }
        }
        let record = table.spilled.get_mut(&atom).expect("reached current atom");
        record.lit = !record.lit;
    }
}

impl Theory for TheoryHub<UfOnly> {
    type IncompleteReason = Infallible;

    fn certificate_payload(&self, clause: &[Lit]) -> Option<crate::certify::TheoryPayload> {
        self.mode.egraph.certificate_payload(clause)
    }

    fn certificate_payload_bound(
        &self,
        clause: &[Lit],
        positions: &[Option<u32>],
    ) -> Option<crate::certify::TheoryPayload> {
        self.mode
            .egraph
            .certificate_payload_bound(clause, positions)
    }

    #[inline]
    fn push_level(&mut self) {
        self.mode.egraph.push_level();
    }

    #[inline]
    fn pop_levels(&mut self, levels: u32) {
        self.mode.egraph.pop_levels(levels);
    }

    #[inline]
    fn assert_lits(&mut self, lits: &[Lit], ctx: &mut TheoryCtx<'_>) {
        self.mode.egraph.assert_lits(lits, ctx);
    }

    #[inline]
    fn final_check(&mut self, ctx: &mut TheoryCtx<'_>) -> FinalCheck<Self::IncompleteReason> {
        self.mode.egraph.final_check(ctx)
    }

    #[inline]
    fn explain(&mut self, lit: Lit, out: &mut Vec<Lit>) {
        self.mode.egraph.explain(lit, out);
    }
}

#[allow(
    dead_code,
    reason = "Combined-theory dispatch is exercised with test plugins while QF_UF uses UfOnly."
)]
impl TheoryHub<Combined> {
    pub(super) fn new_combined(plugins: Vec<PluginSlot>) -> Result<Self, HubError> {
        for (index, plugin) in plugins.iter().enumerate() {
            let id = plugin.id();
            if id == PluginId::EUF || plugins[..index].iter().any(|other| other.id() == id) {
                return Err(HubError::DuplicatePlugin(id));
            }
        }
        Ok(Self {
            identities: HubIdentities {
                atom_observers: PluginSets::new(plugins.len()),
                node_observers: PluginSets::new(plugins.len()),
                ..HubIdentities::default()
            },
            mode: Combined {
                combination: None,
                consumption_witnesses: std::rc::Rc::default(),
                egraph: Euf::new(),
                euf_atoms: Vec::new(),
                plugins,
                explanations: ExplanationStore::default(),
                events: Vec::new(),
                invalid_progress: None,
            },
        })
    }

    pub(crate) fn enable_combination(
        &mut self,
        nodes: &[NodeId],
        pause: std::rc::Rc<std::cell::Cell<bool>>,
    ) {
        self.mode.combination = Some(Combination {
            nodes: nodes.iter().copied().collect(),
            congruences: FxHashSet::default(),
            known: FxHashSet::default(),
            pending: Vec::new(),
            pause,
        });
    }
    pub(crate) fn combination_congruences(&self) -> Vec<(NodeId, NodeId)> {
        self.mode
            .combination
            .as_ref()
            .map(|state| state.congruences.iter().copied().collect())
            .unwrap_or_default()
    }

    fn record_combination_congruences(&mut self) {
        let Some(state) = self.mode.combination.as_mut() else {
            return;
        };
        for event in &self.mode.events {
            if let EufEvent::Merge(event) = event {
                if event.reason == super::plugin::MergeReason::Congruence {
                    state.congruences.insert((event.left, event.right));
                }
            }
        }
    }

    pub(crate) fn combination_known(&mut self, a: NodeId, b: NodeId) {
        if let Some(p) = &mut self.mode.combination {
            p.known.insert((a.0.min(b.0), a.0.max(b.0)));
        }
    }
    pub(crate) fn combination_root(&self, a: NodeId) -> NodeId {
        self.mode.egraph.root(a)
    }
    pub(crate) fn take_combination(&mut self) -> Vec<(NodeId, NodeId, Vec<Lit>)> {
        if let Some(p) = &mut self.mode.combination {
            p.pause.set(false);
            std::mem::take(&mut p.pending)
        } else {
            Vec::new()
        }
    }
    fn plugin_index(&self, id: PluginId) -> Result<usize, HubError> {
        self.mode
            .plugins
            .iter()
            .position(|plugin| plugin.id() == id)
            .ok_or(HubError::UnknownPlugin(id))
    }

    pub(super) fn claim_atom(
        &mut self,
        id: AtomId,
        kind: AtomKind,
        lit: Lit,
        owner: PluginId,
    ) -> Result<Lit, HubError> {
        if owner != PluginId::EUF {
            self.plugin_index(owner)?;
        }
        self.identities.claim_atom::<true>(id, kind, lit, owner)
    }

    pub(super) fn observe_atom(&mut self, id: AtomId, plugin: PluginId) -> Result<(), HubError> {
        let slot = self.plugin_index(plugin)?;
        self.identities.observe_atom(id, plugin, slot)
    }

    pub(super) fn register_equality_atom(
        &mut self,
        id: AtomId,
        kind: AtomKind,
        lit: Lit,
        left: NodeId,
        right: NodeId,
    ) -> Result<Lit, HubError> {
        let atom = EufAtom::Equality(left, right);
        let is_new = euf_atom_is_new(&self.mode.euf_atoms, lit.var(), atom)?;
        self.identities
            .claim_atom::<true>(id, kind, lit, PluginId::EUF)?;
        if is_new {
            attach_euf_atom(
                &mut self.mode.egraph,
                &mut self.mode.euf_atoms,
                lit.var(),
                atom,
            );
        }
        Ok(lit)
    }

    pub(super) fn register_boolean_atom(
        &mut self,
        id: AtomId,
        kind: AtomKind,
        lit: Lit,
        node: NodeId,
    ) -> Result<Lit, HubError> {
        let atom = EufAtom::Boolean(node);
        let is_new = euf_atom_is_new(&self.mode.euf_atoms, lit.var(), atom)?;
        self.identities
            .claim_atom::<true>(id, kind, lit, PluginId::EUF)?;
        if is_new {
            attach_euf_atom(
                &mut self.mode.egraph,
                &mut self.mode.euf_atoms,
                lit.var(),
                atom,
            );
        }
        Ok(lit)
    }

    pub(super) fn intern_term(
        &mut self,
        id: IrId,
        sort: Sort,
        role: ENodeRole,
        func: FuncId,
        args: &[NodeId],
    ) -> Result<NodeId, HubError> {
        validate_role(role)?;
        if let Some(record) = self.identities.terms.get(&id) {
            if record.sort == sort && record.role == role {
                return Ok(record.node);
            }
            return Err(HubError::TermIdentityConflict(id));
        }
        let node = self.mode.egraph.app(func, args);
        self.identities.bind_term(id, sort, node, role)
    }

    pub(super) fn bind_existing_term(
        &mut self,
        id: IrId,
        sort: Sort,
        role: ENodeRole,
        node: NodeId,
    ) -> Result<NodeId, HubError> {
        validate_role(role)?;
        self.identities.bind_term(id, sort, node, role)
    }

    pub(super) fn internalize_atom(
        &mut self,
        plugin: PluginId,
        atom: AtomId,
    ) -> Result<(), HubError> {
        let index = self.plugin_index(plugin)?;
        let view = self.identities.atom_view(atom)?;
        let mut cx = PluginBuildCtx::new(plugin);
        {
            cx.arithmetic = self.mode.explanations.arithmetic.clone();
        }
        let interest = self.mode.plugins[index].internalize_atom(view, &mut cx)?;
        if interest == AtomInterest::Observe {
            self.identities.observe_atom(atom, plugin, index)?;
        }
        Ok(())
    }

    pub(super) fn internalize_shared_term(
        &mut self,
        plugin: PluginId,
        term: IrId,
    ) -> Result<(), HubError> {
        let index = self.plugin_index(plugin)?;
        let view = self.identities.term_view(term)?;
        let mut cx = PluginBuildCtx::new(plugin);
        {
            cx.arithmetic = self.mode.explanations.arithmetic.clone();
            // The hub's record of the named term alone: a copy of every shared
            // term on each call made building a hub quadratic in its terms.
            cx.shared_terms = vec![view];
        }
        self.mode.plugins[index].internalize_shared_term(view, &mut cx)?;
        self.identities.observe_term(term, plugin, index)
    }

    fn arithmetic_assertion_count(&self) -> usize {
        self.mode
            .plugins
            .iter()
            .filter_map(|plugin| match plugin {
                PluginSlot::Lra(plugin) => Some(plugin.assertion_count()),
                _ => None,
            })
            .try_fold(0usize, |total, count| total.checked_add(count))
            .expect("arithmetic assertion count fits the address space")
    }

    #[cfg(test)]
    pub(super) fn dispatch_facts_only(&mut self, lits: &[Lit], ctx: &mut TheoryCtx<'_>) {
        self.dispatch_facts(lits, ctx);
    }

    fn dispatch_facts(&mut self, lits: &[Lit], ctx: &mut TheoryCtx<'_>) {
        let control = self.mode.explanations.control.clone();
        let accounting = control.as_ref().filter(|control| control.has_work_slice());
        let before = accounting.map(|_| self.arithmetic_assertion_count());
        let identities = &self.identities;
        let Combined {
            plugins,
            explanations,
            egraph,
            ..
        } = &mut self.mode;
        for (slot, plugin) in plugins.iter_mut().enumerate() {
            let id = plugin.id();
            for &lit in lits {
                let Some(atoms) = identities.local_atoms.get(lit.var().index()) else {
                    continue;
                };
                for &local in atoms {
                    if identities.receives_atom(id, slot, local) {
                        let atom = local.id;
                        let mut plugin_ctx = PluginCtx::new(id, ctx, explanations);
                        plugin_ctx.bind_egraph(egraph);
                        plugin_ctx.bind_control(control.clone());
                        plugin.assert_fact(atom, !lit.is_negated(), &mut plugin_ctx);
                    }
                }
            }
        }
        if let Some((control, before)) = accounting.zip(before) {
            let added = self
                .arithmetic_assertion_count()
                .checked_sub(before)
                .expect("fact dispatch preserves existing arithmetic assertions");
            control.account_work(added);
        }
    }

    fn dispatch_events(&mut self, ctx: &mut TheoryCtx<'_>) {
        let control = self.mode.explanations.control.clone();
        let events = std::mem::take(&mut self.mode.events);
        for event in events.iter().copied() {
            let (left, right) = match event {
                EufEvent::Merge(event) => (event.left, event.right),
                EufEvent::Disequality(event) => (event.left, event.right),
            };
            if matches!(event, EufEvent::Merge(_)) {
                if let Some(p) = &mut self.mode.combination {
                    if p.nodes.contains(&left)
                        && p.nodes.contains(&right)
                        && p.known.insert((left.0.min(right.0), left.0.max(right.0)))
                    {
                        let mut premises = Vec::new();
                        self.mode
                            .egraph
                            .explain_equal_nodes(left, right, &mut premises);
                        p.pending.push((left, right, premises));
                        p.pause.set(true);
                    }
                }
            }
            if self.identities.event_unobserved(left, right) {
                continue;
            }
            for (slot, plugin) in self.mode.plugins.iter_mut().enumerate() {
                let id = plugin.id();
                let reaches = self.identities.observes_node(id, slot, left)
                    || self.identities.observes_node(id, slot, right);
                if !reaches {
                    continue;
                }
                let mut plugin_ctx = PluginCtx::new(id, ctx, &mut self.mode.explanations);
                plugin_ctx.bind_egraph(&mut self.mode.egraph);
                plugin_ctx.bind_control(control.clone());
                match event {
                    EufEvent::Merge(event) => plugin.on_merge(event, &mut plugin_ctx),
                    EufEvent::Disequality(event) => plugin.on_disequality(event, &mut plugin_ctx),
                }
                if plugin_ctx.in_conflict() {
                    break;
                }
            }
            if ctx.in_conflict() {
                break;
            }
        }
        self.mode.events = events;
        self.mode.events.clear();
    }

    pub(super) fn check_plugins(
        &mut self,
        effort: CheckEffort,
        ctx: &mut TheoryCtx<'_>,
    ) -> FinalCheck<HubIncompleteReason> {
        let control = self.mode.explanations.control.clone();
        let mut progressed = false;
        let mut incomplete = None;
        for plugin in &mut self.mode.plugins {
            let id = plugin.id();
            let mut plugin_ctx = PluginCtx::new(id, ctx, &mut self.mode.explanations);
            plugin_ctx.bind_egraph(&mut self.mode.egraph);
            plugin_ctx.bind_control(control.clone());
            let result = plugin.check(effort, &mut plugin_ctx);
            for atom in plugin_ctx.take_fresh_atoms() {
                self.identities
                    .claim_atom::<true>(atom.id, atom.kind, atom.lit, atom.owner)
                    .expect("fresh arithmetic atom has one owner and binding");
            }
            let emitted = plugin_ctx.progressed();
            progressed |= emitted;
            match result {
                PluginCheck::Done => {}
                PluginCheck::Progress if !emitted => {
                    let reason = HubIncompleteReason {
                        plugin: id,
                        kind: IncompleteKind::NoProgress,
                    };
                    self.mode.invalid_progress.get_or_insert(reason);
                    incomplete.get_or_insert(reason);
                }
                PluginCheck::Progress => {}
                PluginCheck::Incomplete(kind) => {
                    incomplete.get_or_insert(HubIncompleteReason { plugin: id, kind });
                }
            }
            if ctx.in_conflict() {
                return FinalCheck::Progress;
            }
        }
        if progressed {
            FinalCheck::Progress
        } else if let Some(reason) = self.mode.invalid_progress {
            FinalCheck::Incomplete(reason)
        } else if let Some(reason) = incomplete {
            FinalCheck::Incomplete(reason)
        } else {
            FinalCheck::Done
        }
    }

    pub(super) fn value(&self, term: IrId) -> Result<TheoryValue, HubError> {
        let record = self
            .identities
            .terms
            .get(&term)
            .ok_or(HubError::UnknownTerm(term))?;
        let mut value = None;
        for plugin in &self.mode.plugins {
            let Some(candidate) = plugin.value(term) else {
                continue;
            };
            if candidate.sort != record.sort {
                return Err(HubError::ValueSortMismatch {
                    term,
                    expected: record.sort,
                    actual: candidate.sort,
                });
            }
            if value.is_some_and(|previous| previous != candidate) {
                return Err(HubError::ValueConflict(term));
            }
            value = Some(candidate);
        }
        Ok(value.unwrap_or(TheoryValue {
            sort: record.sort,
            kind: TheoryValueKind::EClass(self.mode.egraph.model_root(record.node)),
        }))
    }

    pub(super) fn bind_arithmetic(
        &mut self,
        input: std::rc::Rc<super::lra::Input>,
        control: std::rc::Rc<crate::check_control::CheckControl>,
    ) {
        self.mode.explanations.arithmetic = Some(input);
        self.mode.explanations.control = Some(control);
    }

    pub(super) fn arithmetic(&self, id: PluginId) -> &super::lra::LraPlugin {
        match &self.mode.plugins[self.plugin_index(id).expect("arithmetic plugin registered")] {
            PluginSlot::Lra(plugin) => plugin,
            #[cfg(test)]
            PluginSlot::Mock(_) => panic!("requested arithmetic plugin is a mock"),
            PluginSlot::Datatype(_) => panic!("requested arithmetic plugin is a datatype plugin"),
        }
    }

    pub(super) fn arithmetic_mut(&mut self, id: PluginId) -> &mut super::lra::LraPlugin {
        let index = self.plugin_index(id).expect("arithmetic plugin registered");
        match &mut self.mode.plugins[index] {
            PluginSlot::Lra(plugin) => plugin,
            #[cfg(test)]
            PluginSlot::Mock(_) => panic!("requested arithmetic plugin is a mock"),
            PluginSlot::Datatype(_) => panic!("requested arithmetic plugin is a datatype plugin"),
        }
    }

    pub(super) fn conflict_explanations(
        &self,
    ) -> &[(PluginId, super::plugin::ExplanationKey, Vec<Lit>)] {
        &self.mode.explanations.conflicts
    }

    #[cfg(test)]
    pub(super) fn explain_conflict(
        &mut self,
        plugin: PluginId,
        key: super::plugin::ExplanationKey,
        out: &mut Vec<Lit>,
    ) {
        let index = self
            .plugin_index(plugin)
            .expect("conflict names registered plugin");
        self.mode.plugins[index].explain(key, out);
    }

    #[cfg(test)]
    pub(super) fn level(&self) -> u32 {
        u32::try_from(self.mode.explanations.levels()).expect("level capacity")
    }

    #[cfg(test)]
    fn assert_plugin_levels(&self) {
        for plugin in &self.mode.plugins {
            match plugin {
                PluginSlot::Lra(plugin) => {
                    assert_eq!(plugin.levels(), self.mode.explanations.levels())
                }
                PluginSlot::Datatype(plugin) => {
                    assert_eq!(plugin.levels(), self.mode.explanations.levels())
                }
                PluginSlot::Mock(_) => {}
            }
        }
    }

    /// Routes facts and events by the hashed observer pairs the slot sets replace.
    #[cfg(test)]
    pub(super) fn route_by_reference_for_test(&mut self) {
        self.identities.reference_routing = true;
    }

    #[cfg(test)]
    pub(super) fn mock(&self, id: PluginId) -> &super::tests::MockPlugin {
        let index = self.plugin_index(id).expect("mock plugin is registered");
        match &self.mode.plugins[index] {
            PluginSlot::Mock(plugin) => plugin,
            PluginSlot::Lra(_) => panic!("requested mock is an arithmetic plugin"),
            PluginSlot::Datatype(_) => panic!("requested mock is a datatype plugin"),
        }
    }

    #[cfg(test)]
    pub(super) fn mock_mut(&mut self, id: PluginId) -> &mut super::tests::MockPlugin {
        let index = self.plugin_index(id).expect("mock plugin is registered");
        match &mut self.mode.plugins[index] {
            PluginSlot::Mock(plugin) => plugin,
            PluginSlot::Lra(_) => panic!("requested mock is an arithmetic plugin"),
            PluginSlot::Datatype(_) => panic!("requested mock is a datatype plugin"),
        }
    }

    #[cfg(test)]
    pub(super) fn atom_count(&self) -> usize {
        self.identities.atoms.len()
    }

    /// Bytes the atom records are held in.
    #[cfg(test)]
    pub(super) fn atom_table_bytes(&self) -> usize {
        self.identities.atoms.bytes()
    }

    pub(super) fn atom_view(&self, atom: AtomId) -> Result<AtomView, HubError> {
        self.identities.atom_view(atom)
    }

    fn bind_consumption_witness(
        &self,
        owner: PluginId,
        record: super::TheoryWitnessRecord,
        clause: &[Lit],
    ) -> Option<super::TheoryWitnessRecord> {
        if !record.is_bound_to(owner, clause) {
            return None;
        }
        if let Some(key) = record.explanation {
            let stored = match &record.evidence {
                super::TheoryWitnessEvidence::Arithmetic(_) => {
                    self.mode.explanations.conflicts.iter().any(
                        |(owner, stored_key, stored_clause)| {
                            *owner == record.owner
                                && *stored_key == key
                                && *stored_clause == record.emitted_clause
                        },
                    )
                }
                super::TheoryWitnessEvidence::ArithmeticPropagation { binding, .. } => self
                    .mode
                    .explanations
                    .causal
                    .resolve(&record.emitted_clause)
                    .is_some_and(|captured| {
                        std::rc::Rc::ptr_eq(&captured, binding)
                            && binding.matches(record.owner, key, &record.emitted_clause)
                    }),
                // A datatype key is the one captured when SAT requested the
                // explanation or when the plugin queued the lemma.
                super::TheoryWitnessEvidence::Datatype { binding, .. } => {
                    binding.matches(record.owner, key, &record.emitted_clause)
                }
            };
            if !stored {
                return None;
            }
        }
        let consumed = record.clone();
        self.mode.consumption_witnesses.borrow_mut().push(record);
        Some(consumed)
    }

    /// The datatype witness for `clause`, bound to the explanation key the
    /// hub captured for it, restated over the consumed literal order.
    fn datatype_witness_record(
        &self,
        plugin: &crate::engine::datatype::plugin::DatatypePlugin,
        clause: &[Lit],
    ) -> Option<super::TheoryWitnessRecord> {
        let binding = self.mode.explanations.causal.resolve(clause)?;
        let owner = super::plugin::TheoryPlugin::id(plugin);
        if owner != binding.plugin {
            return None;
        }
        let witness = plugin.witness_record(binding.reason, clause)?.clone();
        let emitted = witness.clause.clone();
        super::TheoryWitnessRecord::datatype(owner, binding, emitted, witness, clause)
    }

    pub(super) fn consumption_witness_records(
        &self,
    ) -> std::cell::Ref<'_, Vec<super::TheoryWitnessRecord>> {
        self.mode.consumption_witnesses.borrow()
    }

    #[cfg(test)]
    pub(super) fn num_nodes(&self) -> u32 {
        self.mode.egraph.num_nodes()
    }
}

impl TheoryHub<Combined> {
    pub(crate) fn new_datatype(
        input: std::rc::Rc<crate::engine::datatype::Input>,
        control: std::rc::Rc<crate::check_control::CheckControl>,
    ) -> Result<Self, HubError> {
        let plugin = crate::engine::datatype::plugin::DatatypePlugin::new(PluginId::new(2), input);
        let mut hub = Self::new_combined(vec![PluginSlot::Datatype(Box::new(plugin))])?;
        hub.mode.explanations.control = Some(control);
        Ok(hub)
    }
    pub(crate) fn theory_witness_records(
        &self,
    ) -> std::rc::Rc<std::cell::RefCell<Vec<super::TheoryWitnessRecord>>> {
        self.mode.consumption_witnesses.clone()
    }
    pub(crate) fn datatype(&self) -> &crate::engine::datatype::plugin::DatatypePlugin {
        match &self.mode.plugins[0] {
            PluginSlot::Datatype(plugin) => plugin,
            _ => panic!("datatype plugin required"),
        }
    }
    pub(crate) fn datatype_true(&self) -> NodeId {
        self.mode.egraph.true_node()
    }
    pub(crate) fn datatype_false(&self) -> NodeId {
        self.mode.egraph.false_node()
    }
    pub(crate) fn datatype_intern(
        &mut self,
        id: IrId,
        sort: Sort,
        func: FuncId,
        args: &[NodeId],
    ) -> Result<NodeId, HubError> {
        self.intern_term(id, sort, ENodeRole::Datatype, func, args)
    }
    pub(crate) fn datatype_bind(
        &mut self,
        id: IrId,
        sort: Sort,
        node: NodeId,
    ) -> Result<NodeId, HubError> {
        self.bind_existing_term(id, sort, ENodeRole::Datatype, node)
    }
    pub(crate) fn datatype_equal(
        &mut self,
        id: AtomId,
        kind: AtomKind,
        lit: Lit,
        left: NodeId,
        right: NodeId,
    ) -> Result<Lit, HubError> {
        self.register_equality_atom(id, kind, lit, left, right)
    }
    pub(crate) fn datatype_boolean(
        &mut self,
        id: AtomId,
        kind: AtomKind,
        lit: Lit,
        node: NodeId,
    ) -> Result<Lit, HubError> {
        self.register_boolean_atom(id, kind, lit, node)
    }
    pub(crate) fn datatype_atom_node(&self, variable: Var) -> NodeId {
        self.mode.egraph.var_atom_node(variable)
    }
    pub(crate) fn datatype_observe_atom(&mut self, id: AtomId) -> Result<(), HubError> {
        let plugin = PluginId::new(2);
        let index = self.plugin_index(plugin)?;
        let view = self.identities.atom_view(id)?;
        let mut cx = PluginBuildCtx::new(plugin);
        if self.mode.plugins[index].internalize_atom(view, &mut cx)? == AtomInterest::Observe {
            self.identities.observe_atom(id, plugin, index)?;
        }
        Ok(())
    }
    pub(crate) fn datatype_observe_term(&mut self, id: IrId) -> Result<(), HubError> {
        let plugin = PluginId::new(2);
        let index = self.plugin_index(plugin)?;
        let view = self.identities.term_view(id)?;
        let mut cx = PluginBuildCtx::new(plugin);
        self.mode.plugins[index].internalize_shared_term(view, &mut cx)?;
        self.identities.observe_term(id, plugin, index)
    }
    #[cfg(test)]
    pub(crate) fn datatype_rebind_certificate_nodes(
        &mut self,
        input: &crate::engine::datatype::Input,
    ) {
        for term in &input.terms {
            let node = self.identities.terms[&term.id].node;
            let source = match term.operator {
                crate::term::Operator::BoolConst(value) => crate::certify::QfUfNode::Bool(value),
                _ => crate::certify::QfUfNode::Term(crate::certify::TermRef::Original(term.term)),
            };
            self.mode.egraph.bind_certificate_node(node, source);
        }
    }
    pub(crate) fn datatype_certificate_node(
        &mut self,
        node: NodeId,
        term: crate::certify::QfUfNode,
    ) {
        self.mode.egraph.bind_certificate_node(node, term);
    }
}

impl Theory for TheoryHub<Combined> {
    type IncompleteReason = HubIncompleteReason;

    fn preferred_phase(&self, variable: Var) -> Option<bool> {
        if !self
            .mode
            .plugins
            .iter()
            .any(|slot| matches!(slot, PluginSlot::Lra(plugin) if plugin.model_phases_enabled()))
        {
            return None;
        }
        for atom in self.identities.local_atoms.get(variable.index())? {
            for slot in &self.mode.plugins {
                if let PluginSlot::Lra(plugin) = slot {
                    if let Some(phase) = plugin.preferred_phase(atom.id) {
                        return Some(phase);
                    }
                }
            }
        }
        None
    }

    fn theory_witness_record(&self, clause: &[Lit]) -> Option<super::TheoryWitnessRecord> {
        for slot in &self.mode.plugins {
            let record = match slot {
                PluginSlot::Lra(plugin) => {
                    if let Some(propagation) = plugin.propagation.as_ref() {
                        if let Some(binding) = self.mode.explanations.causal.resolve(clause) {
                            if super::lra::propagation::is_propagation_key(binding.reason) {
                                let record = propagation.witness(slot.id(), binding, clause)?;
                                return self.bind_consumption_witness(slot.id(), record, clause);
                            }
                        }
                    }
                    plugin.theory_witness_record_for_clause(clause)
                }
                PluginSlot::Datatype(plugin) => self.datatype_witness_record(plugin, clause),
                #[cfg(test)]
                PluginSlot::Mock(_) => None,
            };
            let Some(record) = record else {
                continue;
            };
            return self.bind_consumption_witness(slot.id(), record, clause);
        }
        None
    }

    fn certificate_payload(&self, clause: &[Lit]) -> Option<crate::certify::TheoryPayload> {
        self.mode.egraph.certificate_payload(clause)
    }

    fn push_level(&mut self) {
        self.mode.egraph.push_level();
        self.mode.explanations.push_level();
        for plugin in &mut self.mode.plugins {
            plugin.push_level();
        }
        #[cfg(test)]
        self.assert_plugin_levels();
    }

    fn pop_levels(&mut self, levels: u32) {
        let control = self
            .mode
            .explanations
            .control
            .as_ref()
            .filter(|control| control.has_work_slice())
            .cloned();
        let before = control.as_ref().map(|_| self.arithmetic_assertion_count());
        self.mode.egraph.pop_levels(levels);
        self.mode.explanations.pop_levels(levels);
        for plugin in &mut self.mode.plugins {
            plugin.pop_levels(levels);
        }
        if let Some((control, before)) = control.zip(before) {
            let removed = before
                .checked_sub(self.arithmetic_assertion_count())
                .expect("rollback does not add arithmetic assertions");
            control.account_work(removed);
        }
        #[cfg(test)]
        self.assert_plugin_levels();
    }

    fn assert_lits(&mut self, lits: &[Lit], ctx: &mut TheoryCtx<'_>) {
        self.mode.explanations.causal.begin_callback();
        let first = ctx.propagation_count();
        self.mode
            .egraph
            .assert_lits_observed(lits, ctx, &mut self.mode.events);
        self.record_combination_congruences();
        for &lit in ctx.propagations_from(first) {
            self.mode.explanations.clear_euf(lit);
        }
        if ctx.in_conflict() {
            self.mode.events.clear();
            return;
        }
        self.dispatch_facts(lits, ctx);
        if ctx.in_conflict() {
            self.mode.events.clear();
            return;
        }
        self.dispatch_events(ctx);
        if !ctx.in_conflict() {
            let _ = self.check_plugins(CheckEffort::Standard, ctx);
        }
    }

    fn final_check(&mut self, ctx: &mut TheoryCtx<'_>) -> FinalCheck<Self::IncompleteReason> {
        self.mode.explanations.causal.begin_callback();
        let first = ctx.propagation_count();
        let egraph = self.mode.egraph.final_check(ctx);
        for &lit in ctx.propagations_from(first) {
            self.mode.explanations.clear_euf(lit);
        }
        let plugins = self.check_plugins(CheckEffort::Final, ctx);
        match (egraph, plugins) {
            (FinalCheck::Progress, _) | (_, FinalCheck::Progress) => FinalCheck::Progress,
            (_, FinalCheck::Incomplete(reason)) => FinalCheck::Incomplete(reason),
            (FinalCheck::Done, FinalCheck::Done) => FinalCheck::Done,
            (FinalCheck::Incomplete(never), _) => match never {},
        }
    }

    fn explain(&mut self, lit: Lit, out: &mut Vec<Lit>) {
        if let Some((plugin, reason)) = self.mode.explanations.get(lit) {
            let index = self
                .plugin_index(plugin)
                .expect("an explanation names a registered plugin");
            let start = out.len();
            self.mode.plugins[index].explain(reason, out);
            self.mode.explanations.causal.capture(
                plugin,
                reason,
                std::iter::once(lit)
                    .chain(out[start..].iter().map(|other| !*other))
                    .collect(),
            );
        } else {
            self.mode.explanations.causal.clear_active();
            self.mode.egraph.explain(lit, out);
        }
    }
}

#[cfg(test)]
#[path = "witness_binding_tests.rs"]
mod witness_binding_tests;

impl crate::engine::sat::certificate::AttachmentTheory for TheoryHub<Combined> {
    fn reset_certificate_bindings(&mut self) {
        self.mode.explanations.causal.begin_callback();
        self.mode.egraph.clear_certificate_nodes();
    }
}

#[cfg(test)]
mod datatype_tests;
