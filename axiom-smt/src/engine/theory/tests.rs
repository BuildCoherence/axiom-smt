use std::collections::hash_map::Entry;
use std::collections::HashMap;

use crate::engine::euf::{Euf, EufStats, FuncId, NodeId};
use crate::engine::ir::{AtomId, AtomKind, IrArena, IrId};
use crate::engine::lit::{LBool, Lit, Var};
use crate::engine::sat::{SolveResult, SolveUnknown, Solver};
use crate::session::Session;
use crate::term::Sort;

use super::hub::{Combined, TheoryHub, UfOnly};
use super::plugin::*;
use super::{FinalCheck, Theory, TheoryCtx, TheoryRequests};

#[derive(Clone, Copy)]
struct HookPlan {
    propagation: Lit,
    hint: Lit,
    assumption: Lit,
    reject: Lit,
    reason: ExplanationKey,
}

#[derive(Clone, Copy)]
struct MockMark {
    facts: usize,
    merges: usize,
    disequalities: usize,
}

pub(super) struct MockPlugin {
    id: PluginId,
    observed_atoms: Vec<AtomId>,
    shared_terms: Vec<IrId>,
    build_snapshots: Vec<Vec<SharedTermView>>,
    facts: Vec<(AtomId, bool)>,
    merges: Vec<MergeEvent>,
    disequalities: Vec<DisequalityEvent>,
    checks: [PluginCheck; 3],
    explanation: Vec<Lit>,
    hook_plan: Option<HookPlan>,
    standard_exercised: bool,
    final_exercised: bool,
    value: Option<(IrId, Sort, NodeId, NodeId)>,
    marks: Vec<MockMark>,
}

impl MockPlugin {
    fn new(id: PluginId) -> Self {
        Self {
            id,
            observed_atoms: Vec::new(),
            shared_terms: Vec::new(),
            build_snapshots: Vec::new(),
            facts: Vec::new(),
            merges: Vec::new(),
            disequalities: Vec::new(),
            checks: [PluginCheck::Done; 3],
            explanation: Vec::new(),
            hook_plan: None,
            standard_exercised: false,
            final_exercised: false,
            value: None,
            marks: Vec::new(),
        }
    }

    fn with_checks(mut self, checks: [PluginCheck; 3]) -> Self {
        self.checks = checks;
        self
    }

    fn with_hooks(mut self, plan: HookPlan, explanation: Vec<Lit>) -> Self {
        self.hook_plan = Some(plan);
        self.explanation = explanation;
        self
    }

    fn check_index(effort: CheckEffort) -> usize {
        match effort {
            CheckEffort::Standard => 0,
            CheckEffort::Full => 1,
            CheckEffort::Final => 2,
        }
    }
}

impl TheoryPlugin for MockPlugin {
    fn id(&self) -> PluginId {
        self.id
    }

    fn internalize_atom(
        &mut self,
        atom: AtomView,
        cx: &mut PluginBuildCtx,
    ) -> Result<AtomInterest, HubError> {
        assert_eq!(cx.plugin(), self.id);
        self.observed_atoms.push(atom.id);
        self.build_snapshots.push(cx.shared_terms.clone());
        Ok(AtomInterest::Observe)
    }

    fn internalize_shared_term(
        &mut self,
        term: SharedTermView,
        cx: &mut PluginBuildCtx,
    ) -> Result<(), HubError> {
        assert_eq!(cx.plugin(), self.id);
        self.shared_terms.push(term.id);
        self.build_snapshots.push(cx.shared_terms.clone());
        Ok(())
    }

    fn assert_fact(&mut self, atom: AtomId, value: bool, _cx: &mut PluginCtx<'_, '_>) {
        self.facts.push((atom, value));
    }

    fn on_merge(&mut self, event: MergeEvent, _cx: &mut PluginCtx<'_, '_>) {
        self.merges.push(event);
    }

    fn on_disequality(&mut self, event: DisequalityEvent, _cx: &mut PluginCtx<'_, '_>) {
        self.disequalities.push(event);
    }

    fn check(&mut self, effort: CheckEffort, cx: &mut PluginCtx<'_, '_>) -> PluginCheck {
        if effort == CheckEffort::Standard && !self.standard_exercised {
            if let Some(plan) = self.hook_plan {
                self.standard_exercised = true;
                let global = cx.global_guard().unwrap();
                let atom = cx.new_atom(Some(global)).unwrap();
                cx.add_guarded_clause(Some(global), &[atom.pos()]).unwrap();
                let assumption = cx.assumption_guard(plan.assumption).unwrap();
                cx.add_guarded_clause(Some(assumption), &[plan.propagation])
                    .unwrap();
                cx.phase_hint(plan.hint).unwrap();
                cx.decision_hint(plan.hint).unwrap();
                cx.propagate(plan.propagation, plan.reason);
            }
        }
        if effort == CheckEffort::Final && !self.final_exercised {
            if let Some(plan) = self.hook_plan {
                self.final_exercised = true;
                let guard = cx.global_guard().unwrap();
                cx.reject_model(Some(guard), &[plan.reject]).unwrap();
            }
        }
        self.checks[Self::check_index(effort)]
    }

    fn explain(&mut self, reason: ExplanationKey, out: &mut Vec<Lit>) {
        assert_eq!(Some(reason), self.hook_plan.map(|plan| plan.reason));
        out.extend_from_slice(&self.explanation);
    }

    fn value(&self, term: IrId) -> Option<TheoryValue> {
        let (value_term, sort, inactive, active) = self.value?;
        (term == value_term).then_some(TheoryValue {
            sort,
            kind: TheoryValueKind::EClass(if self.facts.is_empty() {
                inactive
            } else {
                active
            }),
        })
    }

    fn push_level(&mut self) {
        self.marks.push(MockMark {
            facts: self.facts.len(),
            merges: self.merges.len(),
            disequalities: self.disequalities.len(),
        });
    }

    fn pop_levels(&mut self, levels: u32) {
        assert!(levels as usize <= self.marks.len());
        if levels == 0 {
            return;
        }
        let keep = self.marks.len() - levels as usize;
        let mark = self.marks[keep];
        self.marks.truncate(keep);
        self.facts.truncate(mark.facts);
        self.merges.truncate(mark.merges);
        self.disequalities.truncate(mark.disequalities);
    }
}

struct IrFixture {
    arena: IrArena,
    sort: Sort,
    terms: [IrId; 5],
}

impl IrFixture {
    fn new() -> Self {
        let mut session = Session::new();
        let sort = session.declare_sort("U").unwrap();
        let declarations = [
            session.declare("a", &[], sort).unwrap(),
            session.declare("b", &[], sort).unwrap(),
            session.declare("c", &[], sort).unwrap(),
            session.declare("d", &[], sort).unwrap(),
            session.declare("e", &[], sort).unwrap(),
        ];
        let mut arena = IrArena::try_new(session.bool_sort()).unwrap();
        let terms = declarations.map(|declaration| {
            arena
                .intern_application(declaration, &[], sort, &[])
                .unwrap()
        });
        Self { arena, sort, terms }
    }

    fn equality(&mut self, left: usize, right: usize) -> (AtomId, AtomKind) {
        let atom = self
            .arena
            .intern_equality_atom(self.terms[left], self.terms[right])
            .unwrap();
        (atom, self.arena.atom(atom).unwrap())
    }
}

/// The 800 atoms of a fresh arena with their kinds, in atom order: the equalities over 40
/// constants and 20 propositions.
fn many_atoms() -> Vec<(AtomId, AtomKind)> {
    let mut session = Session::new();
    let sort = session.declare_sort("U").unwrap();
    let boolean = session.bool_sort();
    let mut arena = IrArena::try_new(boolean).unwrap();
    let constants: Vec<IrId> = (0..40)
        .map(|index| {
            let declaration = session.declare(format!("c{index}"), &[], sort).unwrap();
            arena
                .intern_application(declaration, &[], sort, &[])
                .unwrap()
        })
        .collect();
    let mut atoms = Vec::new();
    for (index, &left) in constants.iter().enumerate() {
        for &right in &constants[index + 1..] {
            let atom = arena.intern_equality_atom(left, right).unwrap();
            atoms.push((atom, arena.atom(atom).unwrap()));
        }
        if index % 2 == 0 {
            let declaration = session.declare(format!("p{index}"), &[], boolean).unwrap();
            let term = arena
                .intern_application(declaration, &[], boolean, &[])
                .unwrap();
            let atom = arena.intern_boolean_atom(term).unwrap();
            atoms.push((atom, arena.atom(atom).unwrap()));
        }
    }
    atoms
}

fn combined_hub(plugin: PluginId) -> TheoryHub<Combined> {
    TheoryHub::<Combined>::new_combined(vec![PluginSlot::Mock(Box::new(MockPlugin::new(plugin)))])
        .unwrap()
}

#[test]
fn hub_atoms_keep_the_records_of_a_claim_map() {
    let arenas = [many_atoms(), many_atoms()];
    let plugin = PluginId::new(2);
    let mut hub = combined_hub(plugin);
    let mut plain = TheoryHub::<UfOnly>::new_uf_only();
    let mut model: HashMap<AtomId, AtomView> = HashMap::new();
    let mut state = 0x9e37_79b9_u32;
    let mut next = |bound: usize| {
        state = state.wrapping_mul(1_664_525).wrapping_add(1_013_904_223);
        (state >> 8) as usize % bound
    };
    for _ in 0..6000 {
        let atoms = &arenas[usize::from(next(8) == 0)];
        let position = next(atoms.len());
        let (id, own) = atoms[position];
        let kind = match (next(16), own) {
            (0, _) => arenas[0][next(800)].1,
            (1, _) => arenas[1][next(800)].1,
            (2, AtomKind::Equality(left, right)) => AtomKind::Equality(right, left),
            _ => own,
        };
        let lit = if next(16) == 0 {
            Var(900).neg()
        } else {
            Var(position as u32).pos()
        };
        let owner = if next(16) == 0 { plugin } else { PluginId::EUF };
        let claim = AtomView {
            id,
            kind,
            lit,
            owner,
        };
        let expected = match model.entry(id) {
            Entry::Occupied(held) if *held.get() == claim => Ok(lit),
            Entry::Occupied(_) => Err(HubError::AtomIdentityConflict(id)),
            Entry::Vacant(vacant) => {
                vacant.insert(claim);
                Ok(lit)
            }
        };
        assert_eq!(hub.claim_atom(id, kind, lit, owner), expected);
        assert_eq!(plain.claim_atom(id, kind, lit, owner), expected);
    }
    let mut unknown = 0;
    for &(id, _) in arenas.iter().flatten() {
        assert_eq!(plain.atom_lit(id), model.get(&id).map(|held| held.lit));
        match model.get(&id) {
            Some(&held) => assert_eq!(hub.atom_view(id), Ok(held)),
            None => {
                unknown += 1;
                assert_eq!(hub.atom_view(id), Err(HubError::UnknownAtom(id)));
            }
        }
    }
    assert!(unknown > 100);
    assert_eq!(hub.atom_count(), model.len());
    assert_eq!(plain.atom_bindings().count(), model.len());
    let bindings: HashMap<AtomId, Lit> = plain.atom_bindings().collect();
    assert_eq!(
        bindings,
        model.iter().map(|(&id, held)| (id, held.lit)).collect()
    );
    let mut local = plain.local_atoms(Var(900));
    local.sort_by_key(|&atom| arenas.iter().flatten().position(|&(id, _)| id == atom));
    let expected: Vec<AtomId> = arenas
        .iter()
        .flatten()
        .filter_map(|&(id, _)| (model.get(&id)?.lit.var() == Var(900)).then_some(id))
        .collect();
    assert!(expected.len() > 20);
    assert_eq!(local, expected);
}

#[test]
fn hub_atom_claims_meet_across_arenas_and_node_owners() {
    let arenas = [many_atoms(), many_atoms()];
    let mut hub = combined_hub(PluginId::new(2));
    let claim = |hub: &mut TheoryHub<Combined>, id: AtomId, kind: AtomKind, var: u32| {
        hub.claim_atom(id, kind, Var(var).pos(), PluginId::EUF)
    };
    let (odd, own) = arenas[0][70];
    let foreign = arenas[1][70].1;
    assert_eq!(claim(&mut hub, odd, foreign, 0), Ok(Var(0).pos()));
    assert_eq!(
        claim(&mut hub, odd, own, 0),
        Err(HubError::AtomIdentityConflict(odd))
    );
    assert_eq!(claim(&mut hub, odd, foreign, 0), Ok(Var(0).pos()));
    assert_eq!(hub.atom_view(odd).unwrap().kind, foreign);

    let (plain, plain_kind) = arenas[0][71];
    assert_eq!(claim(&mut hub, plain, plain_kind, 1), Ok(Var(1).pos()));
    assert_eq!(
        claim(&mut hub, plain, foreign, 1),
        Err(HubError::AtomIdentityConflict(plain))
    );
    assert_eq!(hub.atom_view(plain).unwrap().kind, plain_kind);

    let (other, other_kind) = arenas[1][71];
    assert_ne!(other_kind, plain_kind);
    assert_eq!(claim(&mut hub, other, other_kind, 2), Ok(Var(2).pos()));
    assert_eq!(
        claim(&mut hub, other, plain_kind, 2),
        Err(HubError::AtomIdentityConflict(other))
    );
    assert_eq!(hub.atom_view(other).unwrap().kind, other_kind);
    assert_eq!(hub.atom_view(plain).unwrap().lit, Var(1).pos());
    assert_eq!(hub.atom_count(), 3);

    let (AtomKind::Equality(near_left, near_right), AtomKind::Equality(far_left, far_right)) =
        (arenas[0][72].1, arenas[1][72].1)
    else {
        panic!("atom 72 is an equality");
    };
    assert!(matches!(arenas[1][39].1, AtomKind::Boolean(_)));
    for (at, mixed) in [
        (72, AtomKind::Equality(near_left, far_right)),
        (73, AtomKind::Equality(far_left, near_right)),
        (39, arenas[1][39].1),
    ] {
        let (id, own) = arenas[0][at];
        assert_eq!(claim(&mut hub, id, mixed, 3), Ok(Var(3).pos()));
        assert_eq!(hub.atom_view(id).unwrap().kind, mixed);
        assert_eq!(
            claim(&mut hub, id, own, 3),
            Err(HubError::AtomIdentityConflict(id))
        );
    }
    assert_eq!(hub.atom_count(), 6);
    assert_eq!(
        hub.atom_view(arenas[1][70].0),
        Err(HubError::UnknownAtom(arenas[1][70].0))
    );
}

#[test]
fn hub_atoms_of_one_arena_take_twenty_bytes_each_at_most() {
    let atoms = many_atoms();
    let mut hub = combined_hub(PluginId::new(2));
    for (position, &(id, kind)) in atoms.iter().enumerate() {
        let lit = Var(position as u32).pos();
        assert_eq!(hub.claim_atom(id, kind, lit, PluginId::EUF), Ok(lit));
    }
    assert!(hub.atom_table_bytes() <= 20 * atoms.len());
}

#[test]
fn a_lone_late_atom_takes_two_kibibytes_at_most() {
    let atoms = many_atoms();
    let mut hub = combined_hub(PluginId::new(2));
    let (id, kind) = atoms[799];
    assert_eq!(
        hub.claim_atom(id, kind, Var(0).pos(), PluginId::EUF),
        Ok(Var(0).pos())
    );
    assert!(hub.atom_table_bytes() <= 2048);
}

fn set_true(values: &mut [LBool], lit: Lit) {
    values[lit.index()] = LBool::True;
    values[(!lit).index()] = LBool::False;
}

#[test]
fn hub_shared_atom_identity_rejects_conflicting_owner() {
    let mut fixture = IrFixture::new();
    let (atom, kind) = fixture.equality(0, 1);
    let plugin = PluginId::new(2);
    let mut hub = TheoryHub::<Combined>::new_combined(vec![PluginSlot::Mock(Box::new(
        MockPlugin::new(plugin),
    ))])
    .unwrap();
    let lit = Var(0).pos();

    assert_eq!(hub.claim_atom(atom, kind, lit, PluginId::EUF), Ok(lit));
    assert_eq!(hub.claim_atom(atom, kind, lit, PluginId::EUF), Ok(lit));
    hub.internalize_atom(plugin, atom).unwrap();
    hub.observe_atom(atom, plugin).unwrap();
    let before = hub.atom_view(atom).unwrap();

    assert_eq!(
        hub.claim_atom(atom, kind, Var(1).pos(), PluginId::EUF),
        Err(HubError::AtomIdentityConflict(atom))
    );
    assert_eq!(
        hub.claim_atom(atom, kind, lit, plugin),
        Err(HubError::AtomIdentityConflict(atom))
    );
    assert_eq!(hub.atom_count(), 1);
    assert_eq!(hub.atom_view(atom), Ok(before));
    assert_eq!(hub.mock(plugin).observed_atoms, vec![atom]);
}

/// Internalizing n shared terms and then atoms copies n term records into the
/// plugins' build contexts: the named term's own record, and none for an atom.
#[test]
fn hub_internalization_copies_only_the_named_shared_term() {
    let mut fixture = IrFixture::new();
    let plugin = PluginId::new(2);
    let mut hub = combined_hub(plugin);
    let mut views = Vec::new();
    for (index, &term) in fixture.terms.iter().enumerate() {
        let node = hub
            .intern_term(
                term,
                fixture.sort,
                ENodeRole::Shared,
                FuncId(index as u32),
                &[],
            )
            .unwrap();
        views.push(SharedTermView {
            id: term,
            sort: fixture.sort,
            node,
            role: ENodeRole::Shared,
        });
    }
    for term in fixture.terms {
        hub.internalize_shared_term(plugin, term).unwrap();
    }
    let atoms = [fixture.equality(0, 1), fixture.equality(2, 3)];
    for (index, &(atom, kind)) in atoms.iter().enumerate() {
        let lit = Var(index as u32).pos();
        hub.register_equality_atom(
            atom,
            kind,
            lit,
            views[2 * index].node,
            views[2 * index + 1].node,
        )
        .unwrap();
        hub.internalize_atom(plugin, atom).unwrap();
    }

    let snapshots = &hub.mock(plugin).build_snapshots;
    let mut expected: Vec<Vec<SharedTermView>> = views.iter().map(|&view| vec![view]).collect();
    expected.extend([Vec::new(), Vec::new()]);
    assert_eq!(snapshots, &expected);
    let copied: usize = snapshots.iter().map(Vec::len).sum();
    assert!(copied <= fixture.terms.len(), "{copied} records copied");
}

#[test]
fn hub_mock_plugin_round_trips_effort_value_explanation_and_backtrack() {
    let mut fixture = IrFixture::new();
    let plugin = PluginId::new(2);
    let propagated = Var(2).pos();
    let hint = Var(3).pos();
    let assumption = Var(4).pos();
    let plan = HookPlan {
        propagation: propagated,
        hint,
        assumption,
        reject: Var(0).neg(),
        reason: ExplanationKey(7),
    };
    let mock = MockPlugin::new(plugin)
        .with_checks([PluginCheck::Progress, PluginCheck::Done, PluginCheck::Done])
        .with_hooks(plan, vec![Var(0).pos()]);
    let mut hub =
        TheoryHub::<Combined>::new_combined(vec![PluginSlot::Mock(Box::new(mock))]).unwrap();
    let mut nodes = [NodeId(0); 5];
    for (index, &term) in fixture.terms.iter().enumerate() {
        nodes[index] = hub
            .intern_term(
                term,
                fixture.sort,
                ENodeRole::Shared,
                FuncId(index as u32),
                &[],
            )
            .unwrap();
    }
    hub.mock_mut(plugin).value = Some((fixture.terms[0], fixture.sort, nodes[0], nodes[1]));
    for term in fixture.terms {
        hub.internalize_shared_term(plugin, term).unwrap();
    }
    let (ab, ab_kind) = fixture.equality(0, 1);
    let (ac, ac_kind) = fixture.equality(0, 2);
    hub.register_equality_atom(ab, ab_kind, Var(0).pos(), nodes[0], nodes[1])
        .unwrap();
    hub.register_equality_atom(ac, ac_kind, Var(1).pos(), nodes[0], nodes[2])
        .unwrap();
    hub.internalize_atom(plugin, ab).unwrap();
    hub.internalize_atom(plugin, ac).unwrap();

    assert_eq!(
        hub.value(fixture.terms[0]).unwrap().kind,
        TheoryValueKind::EClass(nodes[0])
    );
    hub.push_level();
    hub.push_level();
    let mut values = vec![LBool::Undef; 10];
    set_true(&mut values, Var(0).pos());
    set_true(&mut values, Var(1).neg());
    set_true(&mut values, assumption);
    let mut requests = TheoryRequests::default();
    let assumptions = [assumption];
    let mut ctx = TheoryCtx::for_search(&values, 2, &mut requests, &assumptions, 32);
    hub.assert_lits(&[Var(0).pos(), Var(1).neg()], &mut ctx);
    assert!(!ctx.in_conflict());
    assert!(requests.propagations.contains(&propagated));
    assert_eq!(requests.fresh_atoms(), 1);
    assert_eq!(requests.phase_hint(), Some(hint));
    assert_eq!(requests.decision_hint(), Some(hint));
    assert_eq!(requests.lemmas().count(), 2);
    let mut explanation = Vec::new();
    hub.explain(propagated, &mut explanation);
    assert_eq!(explanation, vec![Var(0).pos()]);
    assert_eq!(hub.mock(plugin).facts.len(), 2);
    assert!(!hub.mock(plugin).merges.is_empty());
    assert_eq!(hub.mock(plugin).disequalities.len(), 1);
    assert_eq!(
        hub.value(fixture.terms[0]).unwrap().kind,
        TheoryValueKind::EClass(nodes[1])
    );

    let mut full_requests = TheoryRequests::default();
    let mut full_ctx = TheoryCtx::for_search(&values, 2, &mut full_requests, &[], 32);
    assert_eq!(
        hub.check_plugins(CheckEffort::Full, &mut full_ctx),
        FinalCheck::Done
    );

    let mut final_requests = TheoryRequests::default();
    let mut final_ctx = TheoryCtx::for_final_check(&values, 2, &mut final_requests, &[], 32);
    assert_eq!(hub.final_check(&mut final_ctx), FinalCheck::Progress);
    assert_eq!(final_requests.lemmas().count(), 1);

    hub.pop_levels(2);
    assert!(hub.mock(plugin).facts.is_empty());
    assert!(hub.mock(plugin).merges.is_empty());
    assert!(hub.mock(plugin).disequalities.is_empty());
    assert_eq!(
        hub.value(fixture.terms[0]).unwrap().kind,
        TheoryValueKind::EClass(nodes[0])
    );
}

#[test]
fn hub_final_incomplete_dominates_done_and_preserves_reason() {
    let done = PluginId::new(2);
    let incomplete = PluginId::new(3);
    let make = |order: [PluginId; 2]| {
        let slots = order
            .map(|id| {
                let final_check = if id == incomplete {
                    PluginCheck::Incomplete(IncompleteKind::MockBound)
                } else {
                    PluginCheck::Done
                };
                PluginSlot::Mock(Box::new(MockPlugin::new(id).with_checks([
                    PluginCheck::Done,
                    PluginCheck::Done,
                    final_check,
                ])))
            })
            .into_iter()
            .collect();
        TheoryHub::<Combined>::new_combined(slots).unwrap()
    };
    let expected = FinalCheck::Incomplete(HubIncompleteReason {
        plugin: incomplete,
        kind: IncompleteKind::MockBound,
    });
    for order in [[done, incomplete], [incomplete, done]] {
        let mut hub = make(order);
        let mut requests = TheoryRequests::default();
        let mut ctx = TheoryCtx::for_final_check(&[], 0, &mut requests, &[], 8);
        assert_eq!(hub.final_check(&mut ctx), expected);
    }

    let mut solver = Solver::new(make([done, incomplete]));
    assert_eq!(solver.solve(&[], &mut || false), SolveResult::Unknown);
    assert_eq!(
        solver.unknown_reason(),
        Some(SolveUnknown::Incomplete(HubIncompleteReason {
            plugin: incomplete,
            kind: IncompleteKind::MockBound,
        }))
    );

    let idle = PluginId::new(4);
    let mut hub = TheoryHub::<Combined>::new_combined(vec![PluginSlot::Mock(Box::new(
        MockPlugin::new(idle).with_checks([
            PluginCheck::Done,
            PluginCheck::Done,
            PluginCheck::Progress,
        ]),
    ))])
    .unwrap();
    let mut requests = TheoryRequests::default();
    let mut ctx = TheoryCtx::for_final_check(&[], 0, &mut requests, &[], 8);
    assert_eq!(
        hub.final_check(&mut ctx),
        FinalCheck::Incomplete(HubIncompleteReason {
            plugin: idle,
            kind: IncompleteKind::NoProgress,
        })
    );
}

#[test]
fn hub_enodes_are_limited_to_uf_and_explicitly_shared_terms() {
    let fixture = IrFixture::new();
    let mut hub = TheoryHub::<UfOnly>::new_uf_only();
    let baseline = hub.num_nodes();
    let uf = hub
        .intern_term(
            fixture.terms[0],
            fixture.sort,
            ENodeRole::Uf,
            FuncId(0),
            &[],
        )
        .unwrap();
    assert_eq!(hub.num_nodes(), baseline + 1);
    assert_eq!(
        hub.intern_term(
            fixture.terms[0],
            fixture.sort,
            ENodeRole::Uf,
            FuncId(0),
            &[],
        ),
        Ok(uf)
    );
    assert_eq!(hub.num_nodes(), baseline + 1);
    hub.intern_term(
        fixture.terms[1],
        fixture.sort,
        ENodeRole::Shared,
        FuncId(1),
        &[],
    )
    .unwrap();
    assert_eq!(hub.num_nodes(), baseline + 2);
    hub.intern_term(
        fixture.terms[2],
        fixture.sort,
        ENodeRole::Array,
        FuncId(2),
        &[],
    )
    .unwrap();
    hub.intern_term(
        fixture.terms[3],
        fixture.sort,
        ENodeRole::Datatype,
        FuncId(3),
        &[],
    )
    .unwrap();
    assert_eq!(hub.num_nodes(), baseline + 4);
    assert_eq!(
        hub.intern_term(
            fixture.terms[4],
            fixture.sort,
            ENodeRole::PluginPrivate(PluginId::new(2)),
            FuncId(4),
            &[],
        ),
        Err(HubError::UnsupportedENodeRole(ENodeRole::PluginPrivate(
            PluginId::new(2)
        )))
    );
    assert_eq!(hub.num_nodes(), baseline + 4);
}

#[test]
fn hub_discards_egraph_events_from_conflicting_branch() {
    let mut fixture = IrFixture::new();
    let plugin = PluginId::new(2);
    let mut hub = TheoryHub::<Combined>::new_combined(vec![PluginSlot::Mock(Box::new(
        MockPlugin::new(plugin),
    ))])
    .unwrap();
    let mut nodes = [NodeId(0); 3];
    for (index, node) in nodes.iter_mut().enumerate() {
        *node = hub
            .intern_term(
                fixture.terms[index],
                fixture.sort,
                ENodeRole::Shared,
                FuncId(index as u32),
                &[],
            )
            .unwrap();
        hub.internalize_shared_term(plugin, fixture.terms[index])
            .unwrap();
    }
    for (index, (left, right)) in [(0, 1), (0, 2), (1, 2)].into_iter().enumerate() {
        let (atom, kind) = fixture.equality(left, right);
        hub.register_equality_atom(
            atom,
            kind,
            Var(index as u32).pos(),
            nodes[left],
            nodes[right],
        )
        .unwrap();
    }

    hub.push_level();
    let mut values = vec![LBool::Undef; 6];
    set_true(&mut values, Var(0).pos());
    set_true(&mut values, Var(1).pos());
    set_true(&mut values, Var(2).neg());
    let mut requests = TheoryRequests::default();
    let mut ctx = TheoryCtx::for_search(&values, 1, &mut requests, &[], 8);
    hub.assert_lits(&[Var(0).pos(), Var(1).pos(), Var(2).neg()], &mut ctx);
    assert!(ctx.in_conflict());
    assert!(hub.mock(plugin).merges.is_empty());
    hub.pop_levels(1);

    hub.push_level();
    let values = vec![LBool::Undef; 6];
    let mut requests = TheoryRequests::default();
    let mut ctx = TheoryCtx::for_search(&values, 1, &mut requests, &[], 8);
    hub.assert_lits(&[], &mut ctx);
    assert!(!ctx.in_conflict());
    assert!(hub.mock(plugin).merges.is_empty());
    hub.pop_levels(1);
}

struct PairedSolvers {
    direct: Solver<Euf>,
    hub: Solver<TheoryHub<UfOnly>>,
    terms: [IrId; 3],
    direct_nodes: [NodeId; 3],
    lits: [Lit; 3],
}

impl PairedSolvers {
    fn new() -> Self {
        let mut fixture = IrFixture::new();
        let mut direct = Solver::new(Euf::new());
        let mut hub = Solver::new(TheoryHub::new_uf_only());
        let direct_nodes = [
            direct.theory_mut().app(FuncId(0), &[]),
            direct.theory_mut().app(FuncId(1), &[]),
            direct.theory_mut().app(FuncId(2), &[]),
        ];
        let hub_nodes = [0, 1, 2].map(|index| {
            hub.theory_mut()
                .intern_term(
                    fixture.terms[index],
                    fixture.sort,
                    ENodeRole::Uf,
                    FuncId(index as u32),
                    &[],
                )
                .unwrap()
        });
        let pairs = [(0, 1), (1, 2), (0, 2)];
        let mut lits = [Var(0).pos(); 3];
        for (index, &(left, right)) in pairs.iter().enumerate() {
            let direct_var = direct.new_var();
            let hub_var = hub.new_var();
            assert_eq!(direct_var, hub_var);
            direct
                .theory_mut()
                .register_eq(direct_var, direct_nodes[left], direct_nodes[right]);
            let (atom, kind) = fixture.equality(left, right);
            hub.theory_mut()
                .register_equality_atom(
                    atom,
                    kind,
                    hub_var.pos(),
                    hub_nodes[left],
                    hub_nodes[right],
                )
                .unwrap();
            direct.set_theory_var(direct_var);
            hub.set_theory_var(hub_var);
            lits[index] = direct_var.pos();
        }
        Self {
            direct,
            hub,
            terms: [fixture.terms[0], fixture.terms[1], fixture.terms[2]],
            direct_nodes,
            lits,
        }
    }

    fn solve_and_compare(&mut self, assumptions: &[Lit]) -> SolveResult {
        let direct = self.direct.solve(assumptions, &mut || false);
        let hub = self.hub.solve(assumptions, &mut || false);
        assert_eq!(direct, hub);
        for &lit in &self.lits {
            assert_eq!(self.direct.model_value(lit), self.hub.model_value(lit));
        }
        if direct == SolveResult::Sat {
            let direct_partition = self
                .direct_nodes
                .map(|node| self.direct.theory().model_root(node));
            let hub_partition = self.terms.map(|term| {
                let TheoryValueKind::EClass(root) = self.hub.theory().value(term).unwrap().kind
                else {
                    unreachable!()
                };
                root
            });
            for left in 0..3 {
                for right in 0..3 {
                    assert_eq!(
                        direct_partition[left] == direct_partition[right],
                        hub_partition[left] == hub_partition[right]
                    );
                }
            }
        }
        assert_stats_eq(self.direct.theory().stats(), self.hub.theory().stats());
        direct
    }
}

fn assert_stats_eq(left: &EufStats, right: &EufStats) {
    assert_eq!(left.merges, right.merges);
    assert_eq!(left.congruences, right.congruences);
    assert_eq!(left.propagations, right.propagations);
    assert_eq!(left.conflicts, right.conflicts);
    assert_eq!(left.explanations, right.explanations);
}

#[test]
fn qf_uf_hub_matches_direct_euf_status_model_and_stats() {
    let mut paired = PairedSolvers::new();
    assert_eq!(
        paired.solve_and_compare(&[paired.lits[0], paired.lits[1]]),
        SolveResult::Sat
    );
    assert_eq!(
        paired.solve_and_compare(&[!paired.lits[2]]),
        SolveResult::Sat
    );
    assert_eq!(
        paired.solve_and_compare(&[paired.lits[0], paired.lits[1], !paired.lits[2]]),
        SolveResult::Unsat
    );
}

#[test]
fn uf_compact_identities_reject_conflicts_without_changing_bindings() {
    let mut fixture = IrFixture::new();
    let (atom, kind) = fixture.equality(0, 1);
    let mut hub = TheoryHub::<UfOnly>::new_uf_only();
    let lit = Var(0).pos();
    let node = hub
        .intern_term(
            fixture.terms[0],
            fixture.sort,
            ENodeRole::Shared,
            FuncId(0),
            &[],
        )
        .unwrap();
    assert_eq!(
        hub.intern_term(
            fixture.terms[0],
            fixture.sort,
            ENodeRole::Shared,
            FuncId(0),
            &[]
        ),
        Ok(node)
    );
    assert_eq!(
        hub.intern_term(
            fixture.terms[0],
            fixture.sort,
            ENodeRole::Uf,
            FuncId(0),
            &[]
        ),
        Err(HubError::TermIdentityConflict(fixture.terms[0]))
    );
    assert_eq!(
        hub.bind_existing_term(
            fixture.terms[0],
            fixture.sort,
            ENodeRole::Shared,
            hub.false_node()
        ),
        Err(HubError::TermIdentityConflict(fixture.terms[0]))
    );
    assert_eq!(hub.claim_atom(atom, kind, lit, PluginId::EUF), Ok(lit));
    assert_eq!(hub.claim_atom(atom, kind, lit, PluginId::EUF), Ok(lit));
    assert_eq!(
        hub.claim_atom(atom, kind, Var(1).pos(), PluginId::EUF),
        Err(HubError::AtomIdentityConflict(atom))
    );
    assert_eq!(
        hub.claim_atom(atom, kind, lit, PluginId::new(2)),
        Err(HubError::AtomIdentityConflict(atom))
    );
    assert_eq!(
        hub.claim_atom(
            atom,
            AtomKind::Boolean(fixture.terms[0]),
            lit,
            PluginId::EUF
        ),
        Err(HubError::AtomIdentityConflict(atom))
    );
    assert_eq!(hub.atom_lit(atom), Some(lit));
    assert_eq!(hub.local_atoms(lit.var()), vec![atom]);
    assert_eq!(hub.term_node(fixture.terms[0]), Some(node));
    assert_eq!(
        hub.value(fixture.terms[0]).unwrap().kind,
        TheoryValueKind::EClass(node)
    );
}

#[test]
fn hub_sparse_observers_route_aliases_once_and_survive_backtracking() {
    let mut fixture = IrFixture::new();
    let plugins = [PluginId::new(2), PluginId::new(3), PluginId::new(4)];
    let mut hub = TheoryHub::<Combined>::new_combined(
        plugins
            .iter()
            .map(|&id| PluginSlot::Mock(Box::new(MockPlugin::new(id))))
            .collect(),
    )
    .unwrap();
    let (first, first_kind) = fixture.equality(0, 1);
    let (alias, alias_kind) = fixture.equality(0, 2);
    assert_eq!(
        hub.observe_atom(first, plugins[1]),
        Err(HubError::UnknownAtom(first))
    );
    assert_eq!(
        hub.internalize_shared_term(plugins[1], fixture.terms[0]),
        Err(HubError::UnknownTerm(fixture.terms[0]))
    );
    let left = hub
        .intern_term(
            fixture.terms[0],
            fixture.sort,
            ENodeRole::Shared,
            FuncId(0),
            &[],
        )
        .unwrap();
    let right = hub
        .intern_term(
            fixture.terms[1],
            fixture.sort,
            ENodeRole::Shared,
            FuncId(1),
            &[],
        )
        .unwrap();
    hub.bind_existing_term(fixture.terms[2], fixture.sort, ENodeRole::Shared, left)
        .unwrap();
    hub.register_equality_atom(first, first_kind, Var(0).pos(), left, right)
        .unwrap();
    hub.claim_atom(alias, alias_kind, Var(0).neg(), plugins[0])
        .unwrap();
    for _ in 0..2 {
        hub.observe_atom(first, plugins[0]).unwrap();
        hub.observe_atom(first, plugins[1]).unwrap();
        hub.observe_atom(alias, plugins[0]).unwrap();
        hub.observe_atom(alias, plugins[1]).unwrap();
        for &plugin in &plugins[..2] {
            hub.internalize_shared_term(plugin, fixture.terms[0])
                .unwrap();
            hub.internalize_shared_term(plugin, fixture.terms[2])
                .unwrap();
        }
    }
    let mut values = vec![LBool::Undef; 2];
    set_true(&mut values, Var(0).pos());
    for _ in 0..2 {
        hub.push_level();
        let mut requests = TheoryRequests::default();
        let mut ctx = TheoryCtx::for_search(&values, 1, &mut requests, &[], 32);
        hub.assert_lits(&[Var(0).pos()], &mut ctx);
        assert!(!ctx.in_conflict());
        for &plugin in &plugins[..2] {
            assert_eq!(hub.mock(plugin).facts, vec![(first, true), (alias, true)]);
            assert_eq!(hub.mock(plugin).merges.len(), 1);
        }
        assert!(hub.mock(plugins[2]).facts.is_empty());
        assert!(hub.mock(plugins[2]).merges.is_empty());
        hub.pop_levels(1);
        for plugin in plugins {
            assert!(hub.mock(plugin).facts.is_empty());
            assert!(hub.mock(plugin).merges.is_empty());
        }
    }
}

/// A hub with 66 plugins whose identifiers differ from their slots, so slot sets span two words;
/// random observers over four of five shared terms and ten atoms (four of them plugin-owned aliases). Two
/// fixtures of one seed differ only in their arena, so their atoms are compared by index.
fn routing_fixture(seed: u64, reference: bool) -> (TheoryHub<Combined>, Vec<PluginId>, usize) {
    let mut rng = seed;
    let mut next = move |bound: u64| {
        rng = rng.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = rng;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        (z ^ (z >> 31)) % bound
    };
    let plugins: Vec<PluginId> = (0..66).map(|index| PluginId::new(70 - index)).collect();
    let mut hub = TheoryHub::<Combined>::new_combined(
        plugins
            .iter()
            .map(|&id| PluginSlot::Mock(Box::new(MockPlugin::new(id))))
            .collect(),
    )
    .unwrap();
    if reference {
        hub.route_by_reference_for_test();
    }
    let mut fixture = IrFixture::new();
    let nodes: Vec<NodeId> = (0..5)
        .map(|index| {
            hub.intern_term(
                fixture.terms[index],
                fixture.sort,
                ENodeRole::Shared,
                FuncId(index as u32),
                &[],
            )
            .unwrap()
        })
        .collect();
    let pairs = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)];
    let mut atoms = Vec::new();
    for (index, &(left, right)) in pairs.iter().enumerate() {
        let (atom, kind) = fixture.equality(left, right);
        hub.register_equality_atom(
            atom,
            kind,
            Var(index as u32).pos(),
            nodes[left],
            nodes[right],
        )
        .unwrap();
        atoms.push(atom);
    }
    for left in 0..4 {
        let (atom, kind) = fixture.equality(left, 4);
        let owner = plugins[next(plugins.len() as u64) as usize];
        let variable = Var(next(pairs.len() as u64) as u32);
        let lit = if next(2) == 0 {
            variable.pos()
        } else {
            variable.neg()
        };
        hub.claim_atom(atom, kind, lit, owner).unwrap();
        atoms.push(atom);
    }
    for &plugin in &plugins {
        for &atom in &atoms {
            match next(10) {
                0 => hub.observe_atom(atom, plugin).unwrap(),
                1 => hub.internalize_atom(plugin, atom).unwrap(),
                _ => {}
            }
        }
        // No plugin observes the fourth term, so merges with it reach plugins by one side only.
        for (index, &term) in fixture.terms.iter().enumerate() {
            if index != 3 && next(5) == 0 {
                hub.internalize_shared_term(plugin, term).unwrap();
            }
        }
    }
    (hub, plugins, pairs.len())
}

/// Every plugin receives the same facts, merges and disequalities in the same order under the
/// slot sets as under the hashed observer pairs they replace, across levels and conflicts.
#[test]
fn hub_slot_routing_delivers_the_event_streams_of_hashed_routing() {
    for seed in 0..12 {
        let (mut routed, plugins, variables) = routing_fixture(seed, false);
        let (mut reference, _, _) = routing_fixture(seed, true);
        let mut rng = seed ^ 0x5eed;
        let mut next = move |bound: u64| {
            rng = rng
                .wrapping_mul(6_364_136_223_846_793_005)
                .wrapping_add(1_442_695_040_888_963_407);
            (rng >> 33) % bound
        };
        let mut delivered = 0;
        for _ in 0..30 {
            let levels = 1 + next(3) as u32;
            let mut values = vec![LBool::Undef; 2 * variables];
            for _ in 0..levels {
                let mut lits = Vec::new();
                for variable in (0..variables as u32).map(Var) {
                    let lit = if next(2) == 0 {
                        variable.pos()
                    } else {
                        variable.neg()
                    };
                    if next(3) == 0 && values[lit.index()] == LBool::Undef {
                        lits.push(lit);
                    }
                }
                for &lit in &lits {
                    set_true(&mut values, lit);
                }
                let mut conflicts = [false; 2];
                for (side, hub) in [&mut routed, &mut reference].into_iter().enumerate() {
                    hub.push_level();
                    let mut requests = TheoryRequests::default();
                    let mut ctx = TheoryCtx::for_search(&values, 1, &mut requests, &[], 64);
                    hub.assert_lits(&lits, &mut ctx);
                    conflicts[side] = ctx.in_conflict();
                }
                assert_eq!(conflicts[0], conflicts[1], "seed {seed}");
                for &plugin in &plugins {
                    let (left, right) = (routed.mock(plugin), reference.mock(plugin));
                    let facts = |mock: &MockPlugin| -> Vec<(u32, bool)> {
                        mock.facts
                            .iter()
                            .map(|&(atom, value)| (atom.index(), value))
                            .collect()
                    };
                    assert_eq!(facts(left), facts(right), "seed {seed} plugin {plugin:?}");
                    assert_eq!(left.merges, right.merges, "seed {seed} plugin {plugin:?}");
                    assert_eq!(
                        left.disequalities, right.disequalities,
                        "seed {seed} plugin {plugin:?}"
                    );
                    delivered += left.facts.len() + left.merges.len() + left.disequalities.len();
                }
                if conflicts[0] {
                    break;
                }
            }
            let pushed = routed.mock(plugins[0]).marks.len() as u32;
            routed.pop_levels(pushed);
            reference.pop_levels(pushed);
        }
        assert!(delivered > 0, "seed {seed} delivered nothing");
    }
}

#[test]
fn uf_compact_identities_preserve_all_local_alias_bindings() {
    let mut fixture = IrFixture::new();
    let (first, first_kind) = fixture.equality(0, 1);
    let (alias, alias_kind) = fixture.equality(0, 2);
    let mut hub = TheoryHub::<UfOnly>::new_uf_only();
    hub.claim_atom(first, first_kind, Var(7).pos(), PluginId::EUF)
        .unwrap();
    hub.claim_atom(alias, alias_kind, Var(7).neg(), PluginId::EUF)
        .unwrap();
    hub.claim_atom(first, first_kind, Var(7).pos(), PluginId::EUF)
        .unwrap();
    let aliases = hub.local_atoms(Var(7));
    assert_eq!(aliases.len(), 2);
    assert!(aliases.contains(&first));
    assert!(aliases.contains(&alias));
    assert!(hub.local_atoms(Var(6)).is_empty());
    assert_eq!(hub.atom_lit(first), Some(Var(7).pos()));
    assert_eq!(hub.atom_lit(alias), Some(Var(7).neg()));
    assert_eq!(hub.atom_bindings().count(), 2);
}

#[test]
fn hub_producer_index_preserves_paged_and_spilled_selection() {
    let arenas = [many_atoms(), many_atoms()];
    assert!(matches!(arenas[0][73].1, AtomKind::Equality(_, _)));
    assert!(matches!(arenas[1][115].1, AtomKind::Boolean(_)));
    let mut hub = TheoryHub::<UfOnly>::new_uf_only();
    for (arena, index, literal) in [
        (0, 72, Var(1).neg()),
        (0, 39, Var(1).pos()),
        (0, 73, Var(2).pos()),
        (1, 39, Var(1).neg()),
        (1, 72, Var(3).pos()),
        (1, 73, Var(3).neg()),
        (1, 39, Var(1).neg()),
        (1, 38, Var(3).neg()),
        (1, 74, Var(4).pos()),
        (1, 115, Var(2).neg()),
    ] {
        let (atom, kind) = arenas[arena][index];
        assert_eq!(
            hub.claim_atom(atom, kind, literal, PluginId::EUF),
            Ok(literal)
        );
    }
    assert_eq!(hub.atom_bindings().count(), 9);
    let index = hub.producers_by_variable();
    assert_eq!(index.len(), 4);
    for variable in (0..7).map(Var) {
        assert_eq!(
            index.get(&variable).copied(),
            hub.producer_for_variable(variable)
        );
    }
    assert_eq!(index[&Var(2)], (arenas[0][73].1, Var(2).pos()));
    assert_eq!(index[&Var(1)], (arenas[0][39].1, Var(1).pos()));
    assert_eq!(index[&Var(3)], (arenas[1][38].1, Var(3).neg()));
}

#[test]
fn hub_producer_index_ranks_spilled_boolean_before_equality() {
    let arenas = [many_atoms(), many_atoms()];
    let seed = arenas[0][0];
    let boolean = arenas[1][39];
    let equality = arenas[1][0];
    assert!(matches!(boolean.1, AtomKind::Boolean(_)));
    assert!(matches!(equality.1, AtomKind::Equality(_, _)));
    assert!(!seed.0.same_arena(boolean.0));
    assert!(!seed.0.same_arena(equality.0));
    for reverse in [false, true] {
        let mut hub = TheoryHub::<UfOnly>::new_uf_only();
        assert_eq!(
            hub.claim_atom(seed.0, seed.1, Var(0).pos(), PluginId::EUF),
            Ok(Var(0).pos())
        );
        let mut candidates = [(equality, Var(7).neg()), (boolean, Var(7).pos())];
        if reverse {
            candidates.reverse();
        }
        for ((atom, kind), literal) in candidates {
            assert_eq!(
                hub.claim_atom(atom, kind, literal, PluginId::EUF),
                Ok(literal)
            );
        }
        assert_eq!(hub.atom_bindings().count(), 3);
        assert_eq!(hub.local_atoms(Var(7)).len(), 2);
        assert_eq!(hub.atom_lit(boolean.0), Some(Var(7).pos()));
        assert_eq!(hub.atom_lit(equality.0), Some(Var(7).neg()));
        let index = hub.producers_by_variable();
        assert_eq!(index.len(), 2);
        assert_eq!(index[&Var(7)], (boolean.1, Var(7).pos()));
        assert_eq!(
            index.get(&Var(7)).copied(),
            hub.producer_for_variable(Var(7))
        );
    }
}

#[test]
fn hub_producer_index_preserves_exact_spilled_key_ties() {
    let arenas = [many_atoms(), many_atoms()];
    let seed = arenas[0][0];
    let first = arenas[1][39];
    let second = arenas[1][115];
    assert!(matches!(first.1, AtomKind::Boolean(_)));
    assert!(matches!(second.1, AtomKind::Boolean(_)));
    assert_ne!(first.0, second.0);
    assert!(!seed.0.same_arena(first.0));
    assert!(!seed.0.same_arena(second.0));
    for reverse in [false, true] {
        let mut hub = TheoryHub::<UfOnly>::new_uf_only();
        assert_eq!(
            hub.claim_atom(seed.0, seed.1, Var(0).pos(), PluginId::EUF),
            Ok(Var(0).pos())
        );
        let mut candidates = [(first.0, Var(7).neg()), (second.0, Var(7).pos())];
        if reverse {
            candidates.reverse();
        }
        for (atom, literal) in candidates {
            assert_eq!(
                hub.claim_atom(atom, first.1, literal, PluginId::EUF),
                Ok(literal)
            );
        }
        assert_eq!(hub.atom_bindings().count(), 3);
        assert_eq!(hub.local_atoms(Var(7)).len(), 2);
        assert_eq!(hub.atom_lit(first.0), Some(Var(7).neg()));
        assert_eq!(hub.atom_lit(second.0), Some(Var(7).pos()));
        let expected = hub.producer_for_variable(Var(7)).unwrap();
        assert_eq!(expected.0, first.1);
        let first_spilled = hub
            .atom_bindings()
            .find(|(_, literal)| literal.var() == Var(7))
            .unwrap()
            .1;
        assert_eq!(
            expected.1, first_spilled,
            "an exact-key tie keeps the first actual spilled entry"
        );
        let index = hub.producers_by_variable();
        assert_eq!(index.len(), 2);
        assert_eq!(index[&Var(7)], expected);
    }
}

#[test]
fn an_atom_numbered_from_the_top_of_its_arena_spills() {
    let atoms = many_atoms();
    let mut hub = combined_hub(PluginId::new(2));
    let (first, kind) = atoms[0];
    assert_eq!(
        hub.claim_atom(first, kind, Var(0).pos(), PluginId::EUF),
        Ok(Var(0).pos())
    );
    let top = first.sibling(u32::MAX);
    let (_, other) = atoms[1];
    assert_eq!(
        hub.claim_atom(top, other, Var(1).pos(), PluginId::EUF),
        Ok(Var(1).pos())
    );
    assert_eq!(hub.atom_view(top).unwrap().lit, Var(1).pos());
    assert_eq!(hub.atom_count(), 2);
    assert!(hub.atom_table_bytes() <= 2048);
}

#[test]
fn true_plugin_repropagation_preserves_the_earlier_reason() {
    let first = PluginId::new(2);
    let later = PluginId::new(3);
    let target = Var(2).pos();
    let plan = |key| HookPlan {
        propagation: target,
        hint: Var(3).pos(),
        assumption: Var(4).pos(),
        reject: Var(0).neg(),
        reason: ExplanationKey(key),
    };
    let early = MockPlugin::new(first).with_hooks(plan(7), vec![Var(0).pos()]);
    let mut late = MockPlugin::new(later).with_hooks(plan(8), vec![Var(1).pos()]);
    late.standard_exercised = true;
    let mut hub = TheoryHub::<Combined>::new_combined(vec![
        PluginSlot::Mock(Box::new(early)),
        PluginSlot::Mock(Box::new(late)),
    ])
    .unwrap();
    hub.push_level();
    let mut values = vec![LBool::Undef; 10];
    set_true(&mut values, Var(0).pos());
    set_true(&mut values, Var(4).pos());
    let mut requests = TheoryRequests::default();
    let assumptions = [Var(4).pos()];
    let mut ctx = TheoryCtx::for_search(&values, 1, &mut requests, &assumptions, 32);
    assert_eq!(
        hub.check_plugins(CheckEffort::Standard, &mut ctx),
        FinalCheck::Progress
    );
    assert_eq!(requests.propagations, vec![target]);
    set_true(&mut values, target);
    set_true(&mut values, Var(1).pos());
    hub.mock_mut(later).standard_exercised = false;
    let mut requests = TheoryRequests::default();
    let mut ctx = TheoryCtx::for_search(&values, 1, &mut requests, &assumptions, 32);
    assert_eq!(
        hub.check_plugins(CheckEffort::Standard, &mut ctx),
        FinalCheck::Progress
    );
    assert!(requests.propagations.is_empty());
    let mut reason = Vec::new();
    hub.explain(target, &mut reason);
    assert_eq!(reason, vec![Var(0).pos()]);
    hub.pop_levels(1);
}
