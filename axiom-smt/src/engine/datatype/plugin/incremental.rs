//! The rules the plugin applies as facts and merges arrive, so that a search callback costs work
//! in proportion to what changed rather than a pass over every term.
//!
//! A tester assigned true implies its reconstruction equality, and the false testers of each base
//! are counted, so the last open case is implied and an all-false base is a conflict when it
//! happens. Constructor clashes are found at the merge: the plugin replays the merge events it
//! observes on its own union-find, whose roots carry a constructor label, and two classes with
//! different constructors joining is a conflict. A class that gains a constructor evaluates the
//! testers on its members and makes false each equality between a member and a class holding a
//! different constructor. All of it is undone level by level. The final check still runs every
//! rule over every term, so a merge the plugin does not observe is caught there.

use std::ops::Index;

use super::*;
use crate::engine::ir::AtomKind;

/// Values by e-graph node, dense over node indices; a node never written holds `default`.
struct NodeMap<T> {
    values: Vec<T>,
    default: T,
}

impl<T: Clone> NodeMap<T> {
    fn new(default: T) -> Self {
        Self {
            values: Vec::new(),
            default,
        }
    }

    fn get(&self, node: NodeId) -> &T {
        self.values.get(node.0 as usize).unwrap_or(&self.default)
    }

    fn get_mut(&mut self, node: NodeId) -> &mut T {
        let index = node.0 as usize;
        if index >= self.values.len() {
            self.values.resize(index + 1, self.default.clone());
        }
        &mut self.values[index]
    }

    #[cfg(test)]
    fn values(&self) -> impl Iterator<Item = &T> {
        self.values.iter()
    }
}

impl<T: Clone> Index<&NodeId> for NodeMap<T> {
    type Output = T;

    fn index(&self, node: &NodeId) -> &T {
        self.get(*node)
    }
}

/// One undo record.
#[derive(Clone, Copy)]
enum Undo {
    /// A tester of this base was counted false.
    False(usize),
    /// `child` was joined under `parent`, whose label was `label` and whose uses numbered
    /// `uses` before.
    Union {
        child: NodeId,
        parent: NodeId,
        label: Option<usize>,
        uses: usize,
    },
}

/// An atom on a datatype term that a class gaining a constructor decides.
#[derive(Clone, Copy)]
enum Use {
    /// An equality atom between two datatype terms, by its index among the atoms.
    Equality(usize),
    /// A tester, by its index among the testers.
    Tester(usize),
}

/// The fewest constants for which an enumeration's reconstruction clauses are added up front.
/// Measured on graph-colouring enumerations: from 24 constants up the clauses decide colourings the
/// tester decisions alone do not; below it the count of false testers reaches the last open case
/// sooner than the clauses' extra propagations pay for.
const LARGE_ENUMERATION: usize = 24;

/// What joining two classes found.
#[derive(Debug, Default, Eq, PartialEq)]
struct Joined {
    /// The different constructors labelling the two classes.
    clash: Option<(usize, usize)>,
    /// The root whose first `n` uses belong to the side that just gained a constructor.
    labelled: Option<(NodeId, usize)>,
}

pub(super) struct Watch {
    /// The base and choice of every tester atom.
    choices: FxHashMap<AtomId, (usize, usize)>,
    /// The constructor application of every constructor term node.
    constructors: FxHashMap<NodeId, usize>,
    false_testers: Vec<usize>,
    parent: NodeMap<Option<NodeId>>,
    size: NodeMap<usize>,
    /// The constructor application labelling each root's class.
    label: NodeMap<Option<usize>>,
    /// The atoms on the members of each class, by root.
    uses: NodeMap<Vec<Use>>,
    /// The bound literal of every atom in a use, by atom index and by tester index, so a merge
    /// reads the value of each use without a lookup by atom identity.
    equality_literals: Vec<Option<Lit>>,
    tester_literals: Vec<Option<Lit>>,
    /// The bound tester and reconstruction literals of every choice, by base and choice, so a
    /// tester fact reads its base's literals without a lookup by atom identity.
    choice_literals: Vec<Vec<(Option<Lit>, Option<Lit>)>>,
    /// Whether the enumeration choices' reconstruction clauses are in the solver.
    lemmas: bool,
    trail: Vec<Undo>,
    limits: Vec<usize>,
    ready: bool,
}

impl Default for Watch {
    fn default() -> Self {
        Self {
            choices: FxHashMap::default(),
            constructors: FxHashMap::default(),
            false_testers: Vec::new(),
            parent: NodeMap::new(None),
            size: NodeMap::new(1),
            label: NodeMap::new(None),
            uses: NodeMap::new(Vec::new()),
            equality_literals: Vec::new(),
            tester_literals: Vec::new(),
            choice_literals: Vec::new(),
            lemmas: false,
            trail: Vec::new(),
            limits: Vec::new(),
            ready: false,
        }
    }
}

impl DatatypePlugin {
    /// Indexes the testers, the constructor terms and the atoms on datatype terms once every
    /// term is internalized.
    pub(super) fn prepare_watch(&mut self) {
        if self.watch.ready {
            return;
        }
        for (base, entry) in self.input.bases.iter().enumerate() {
            for (choice, option) in entry.choices.iter().enumerate() {
                self.watch.choices.insert(option.tester, (base, choice));
            }
        }
        for (index, constructor) in self.input.constructors.iter().enumerate() {
            if let Some(term) = self.terms.get(&constructor.id) {
                self.watch.constructors.entry(term.node).or_insert(index);
            }
        }
        for (&node, &index) in &self.watch.constructors {
            *self.watch.label.get_mut(node) = Some(index);
        }
        self.watch.equality_literals = vec![None; self.input.atoms.len()];
        for (index, atom) in self.input.atoms.iter().enumerate() {
            let AtomKind::Equality(left, right) = atom.kind else {
                continue;
            };
            let (Some(left), Some(right)) = (self.terms.get(&left), self.terms.get(&right)) else {
                continue;
            };
            if self.input.signature.sort_index(left.sort).is_some() && left.node != right.node {
                self.watch.equality_literals[index] = self.bindings.get(&atom.id).copied();
                for node in [left.node, right.node] {
                    self.watch.uses.get_mut(node).push(Use::Equality(index));
                }
            }
        }
        self.watch.tester_literals = vec![None; self.input.testers.len()];
        for (index, tester) in self.input.testers.iter().enumerate() {
            if let Some(term) = self.terms.get(&tester.argument) {
                self.watch.tester_literals[index] = self.bindings.get(&tester.id).copied();
                self.watch.uses.get_mut(term.node).push(Use::Tester(index));
            }
        }
        self.watch.choice_literals = self
            .input
            .bases
            .iter()
            .map(|entry| {
                entry
                    .choices
                    .iter()
                    .map(|option| {
                        (
                            self.bindings.get(&option.tester).copied(),
                            self.bindings.get(&option.equality).copied(),
                        )
                    })
                    .collect()
            })
            .collect();
        self.watch.false_testers = vec![0; self.input.bases.len()];
        self.watch.ready = true;
    }

    pub(super) fn watch_push_level(&mut self) {
        self.watch.limits.push(self.watch.trail.len());
    }

    pub(super) fn watch_pop_levels(&mut self, levels: usize) {
        for _ in 0..levels {
            let Some(limit) = self.watch.limits.pop() else {
                return;
            };
            while self.watch.trail.len() > limit {
                match self.watch.trail.pop().expect("trail above its limit") {
                    Undo::False(base) => self.watch.false_testers[base] -= 1,
                    Undo::Union {
                        child,
                        parent,
                        label,
                        uses,
                    } => {
                        self.watch.uses.get_mut(parent).truncate(uses);
                        *self.watch.parent.get_mut(child) = None;
                        let child_size = *self.watch.size.get(child);
                        *self.watch.size.get_mut(parent) -= child_size;
                        *self.watch.label.get_mut(parent) = label;
                    }
                }
            }
        }
    }

    /// A tester assigned true implies its reconstruction; the last open case of a base whose
    /// other testers are false is implied, and a base with every tester false is a conflict.
    pub(super) fn tester_fact(&mut self, atom: AtomId, cx: &mut PluginCtx<'_, '_>) {
        self.prepare_watch();
        let Some(&(base, choice)) = self.watch.choices.get(&atom) else {
            return;
        };
        let tester = self.tester_literal(base, choice);
        if cx.value(tester).is_true() {
            let equality = self.reconstruction_literal(base, choice);
            self.imply(
                equality,
                vec![tester],
                Schema::Constructor { base, choice },
                Vec::new(),
                cx,
            );
            return;
        }
        if !self.count_false(base) {
            return;
        }
        let choices = self.input.bases[base].choices.len();
        let mut false_choices = Vec::with_capacity(choices);
        let mut open = Vec::new();
        for option in 0..choices {
            let literal = self.tester_literal(base, option);
            match cx.value(literal) {
                value if value.is_false() => false_choices.push(!literal),
                value if value.is_true() => return,
                _ => open.push(literal),
            }
        }
        match open[..] {
            [] => self.contradict(false_choices, Schema::Cases { base }, Vec::new(), cx),
            [last] => {
                self.imply(last, false_choices, Schema::Cases { base }, Vec::new(), cx);
            }
            _ => {}
        }
    }

    /// The bound tester literal of `choice` of `base`.
    fn tester_literal(&self, base: usize, choice: usize) -> Lit {
        self.watch.choice_literals[base][choice]
            .0
            .unwrap_or_else(|| self.literal(self.input.bases[base].choices[choice].tester))
    }

    /// The bound reconstruction literal of `choice` of `base`.
    fn reconstruction_literal(&self, base: usize, choice: usize) -> Lit {
        self.watch.choice_literals[base][choice]
            .1
            .unwrap_or_else(|| self.literal(self.input.bases[base].choices[choice].equality))
    }

    /// Adds, once, the reconstruction clause of every choice of a large enumeration base: its
    /// tester implies its equality with the constant. A tester then goes false by propagation when
    /// its equality does, instead of being decided true against a constant the class already
    /// excludes.
    pub(super) fn enumeration_lemmas(&mut self, cx: &mut PluginCtx<'_, '_>) {
        if self.watch.lemmas {
            return;
        }
        self.watch.lemmas = true;
        self.prepare_watch();
        for base in 0..self.input.bases.len() {
            if let Err(reason) = cx.check_control().poll() {
                self.stopped = Some(IncompleteKind::DatatypeStopped(reason));
                return;
            }
            let sort = &self.input.signature.sorts[self.input.bases[base].sort_index];
            if sort.constructors.len() < LARGE_ENUMERATION
                || !sort
                    .constructors
                    .iter()
                    .all(|constructor| constructor.fields.is_empty())
            {
                continue;
            }
            for choice in 0..self.input.bases[base].choices.len() {
                if choice.is_multiple_of(1024) {
                    if let Err(reason) = cx.check_control().poll() {
                        self.stopped = Some(IncompleteKind::DatatypeStopped(reason));
                        return;
                    }
                }
                let clause = vec![
                    self.reconstruction_literal(base, choice),
                    !self.tester_literal(base, choice),
                ];
                let key = self.remember(
                    Witness {
                        schema: Schema::Constructor { base, choice },
                        clause: clause.clone(),
                        equalities: Vec::new(),
                    },
                    Vec::new(),
                );
                let guard = cx
                    .global_guard()
                    .expect("datatype check owns a global guard");
                cx.add_guarded_clause_with_key(Some(guard), &clause, key)
                    .expect("enumeration reconstruction clause belongs to the active check");
            }
        }
    }

    /// Counts a tester of `base` false; true once at most one of its testers can be open.
    fn count_false(&mut self, base: usize) -> bool {
        self.watch.false_testers[base] += 1;
        self.watch.trail.push(Undo::False(base));
        self.watch.false_testers[base] + 1 >= self.input.bases[base].choices.len()
    }

    fn find(&self, mut node: NodeId) -> NodeId {
        while let Some(parent) = *self.watch.parent.get(node) {
            node = parent;
        }
        node
    }

    fn class_label(&self, root: NodeId) -> Option<usize> {
        *self.watch.label.get(root)
    }

    /// Joins the classes of `left` and `right` on the plugin's union-find.
    fn join(&mut self, left: NodeId, right: NodeId) -> Joined {
        let (left, right) = (self.find(left), self.find(right));
        if left == right {
            return Joined::default();
        }
        let (left_label, right_label) = (self.class_label(left), self.class_label(right));
        let size = |node| *self.watch.size.get(node);
        let (child, parent) = if size(left) <= size(right) {
            (left, right)
        } else {
            (right, left)
        };
        let previous = self.class_label(parent);
        let joined = size(child) + size(parent);
        let moved = std::mem::take(self.watch.uses.get_mut(child));
        let uses = self.watch.uses.get_mut(parent);
        let before = uses.len();
        uses.extend_from_slice(&moved);
        *self.watch.uses.get_mut(child) = moved;
        *self.watch.parent.get_mut(child) = Some(parent);
        *self.watch.size.get_mut(parent) = joined;
        *self.watch.label.get_mut(parent) = left_label.or(right_label);
        self.watch.trail.push(Undo::Union {
            child,
            parent,
            label: previous,
            uses: before,
        });
        let labelled = match (self.class_label(child), previous) {
            (None, Some(_)) => Some((child, self.watch.uses.get(child).len())),
            (Some(_), None) => Some((parent, before)),
            _ => None,
        };
        let clash = match (left_label, right_label) {
            (Some(first), Some(second)) => {
                let (one, other) = (
                    &self.input.constructors[first],
                    &self.input.constructors[second],
                );
                ((one.sort_index, one.constructor_index)
                    != (other.sort_index, other.constructor_index))
                    .then_some((first, second))
            }
            _ => None,
        };
        Joined { clash, labelled }
    }

    /// Replays a merge on the plugin's union-find; two different constructors joining is a
    /// constructor clash, and a class gaining a constructor decides the atoms on its members.
    pub(super) fn constructor_merge(&mut self, event: MergeEvent, cx: &mut PluginCtx<'_, '_>) {
        self.prepare_watch();
        let joined = self.join(event.left, event.right);
        if let Some((first, second)) = joined.clash {
            let (one, other) = (
                self.input.constructors[first].id,
                self.input.constructors[second].id,
            );
            if self.root(one, cx) == self.root(other, cx) {
                let mut antecedents = Vec::new();
                let mut equalities = Vec::new();
                self.equality(one, other, cx, &mut antecedents, &mut equalities);
                self.contradict(
                    antecedents,
                    Schema::Disjoint { first, second },
                    equalities,
                    cx,
                );
            }
            return;
        }
        let Some((root, count)) = joined.labelled else {
            return;
        };
        #[cfg(test)]
        let set_aside = work::allocations();
        // The list is set aside while its uses are decided, which never joins classes.
        let uses = std::mem::take(self.watch.uses.get_mut(root));
        #[cfg(test)]
        work::deciding(set_aside, count);
        for &item in &uses[..count] {
            if cx.in_conflict() {
                break;
            }
            match item {
                Use::Equality(index) => self.separate(index, cx),
                Use::Tester(index) => self.decide_tester(index, cx),
            }
        }
        #[cfg(test)]
        work::decided();
        *self.watch.uses.get_mut(root) = uses;
    }

    /// The constructor labelling the class of `term`, when the e-graph agrees.
    fn labelled(&self, term: IrId, cx: &PluginCtx<'_, '_>) -> Option<usize> {
        let label = self.class_label(self.find(self.terms[&term].node))?;
        (self.root(term, cx) == self.root(self.input.constructors[label].id, cx)).then_some(label)
    }

    /// Makes an open equality false when its sides' classes hold different constructors.
    fn separate(&mut self, index: usize, cx: &mut PluginCtx<'_, '_>) {
        let literal = self.watch.equality_literals[index].expect("bound equality");
        if !cx.value(literal).is_undef() {
            return;
        }
        let AtomKind::Equality(left, right) = self.input.atoms[index].kind else {
            return;
        };
        let (Some(first), Some(second)) = (self.labelled(left, cx), self.labelled(right, cx))
        else {
            return;
        };
        let (one, other) = (
            &self.input.constructors[first],
            &self.input.constructors[second],
        );
        if (one.sort_index, one.constructor_index) == (other.sort_index, other.constructor_index) {
            return;
        }
        let (one, other) = (one.id, other.id);
        let mut antecedents = Vec::new();
        cx.explain_eq(
            self.terms[&left].node,
            self.terms[&one].node,
            &mut antecedents,
        );
        cx.explain_eq(
            self.terms[&right].node,
            self.terms[&other].node,
            &mut antecedents,
        );
        self.imply(
            !literal,
            antecedents,
            Schema::Disjoint { first, second },
            vec![(one, other)],
            cx,
        );
    }

    /// Gives a tester the value its argument's constructor decides.
    fn decide_tester(&mut self, index: usize, cx: &mut PluginCtx<'_, '_>) {
        let tester = &self.input.testers[index];
        let Some(label) = self.labelled(tester.argument, cx) else {
            return;
        };
        let argument = tester.argument;
        let literal = self.watch.tester_literals[index].expect("bound tester");
        let constructor = &self.input.constructors[label];
        let desired = if constructor.constructor_index == tester.constructor_index {
            literal
        } else {
            !literal
        };
        if cx.value(desired).is_true() {
            return;
        }
        let mut antecedents = Vec::new();
        let mut equalities = Vec::new();
        self.equality(
            argument,
            constructor.id,
            cx,
            &mut antecedents,
            &mut equalities,
        );
        self.imply(
            desired,
            antecedents,
            Schema::Tester {
                tester: index,
                constructor: label,
            },
            equalities,
            cx,
        );
    }
}

/// The work of labelling merges, counted on this thread for the tests.
#[cfg(test)]
pub(super) mod work {
    use std::cell::Cell;

    thread_local! {
        static DECIDING: Cell<bool> = const { Cell::new(false) };
        /// Uses a labelling merge set out to decide.
        pub(in super::super) static USES: Cell<usize> = const { Cell::new(0) };
        /// Literal lookups by atom identity while a merge decides its uses.
        pub(in super::super) static LOOKUPS: Cell<usize> = const { Cell::new(0) };
        /// Allocations while a merge sets its use list aside, when the allocator counts.
        pub(in super::super) static SET_ASIDE_ALLOCATIONS: Cell<usize> = const { Cell::new(0) };
    }

    pub(in super::super) fn allocations() -> Option<usize> {
        crate::engine::sat::tests::allocations_so_far()
    }

    pub(in super::super) fn deciding(set_aside_from: Option<usize>, uses: usize) {
        if let (Some(before), Some(now)) = (set_aside_from, allocations()) {
            SET_ASIDE_ALLOCATIONS.with(|count| count.set(count.get() + now - before));
        }
        USES.with(|count| count.set(count.get() + uses));
        DECIDING.with(|deciding| deciding.set(true));
    }

    pub(in super::super) fn decided() {
        DECIDING.with(|deciding| deciding.set(false));
    }

    pub(in super::super) fn lookup() {
        if DECIDING.with(Cell::get) {
            LOOKUPS.with(|count| count.set(count.get() + 1));
        }
    }

    pub(in super::super) fn reset() {
        for counter in [&USES, &LOOKUPS, &SET_ASIDE_ALLOCATIONS] {
            counter.with(|count| count.set(0));
        }
    }
}

#[cfg(test)]
mod tests;
