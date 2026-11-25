use super::*;
use crate::check_control::CheckControl;
use crate::query::CheckLimits;
use crate::term::Operator;

/// A plugin holding the terms a solver for `assertions` over naturals and a three-case
/// enumeration internalized, before any search.
fn detached(assertions: &str) -> DatatypePlugin {
    let text = super::super::super::tests::source(
        "(declare-datatype N ((z) (s (p N))))(declare-datatype C ((r) (g) (b)))",
        assertions,
    );
    let control = Rc::new(CheckControl::new(&CheckLimits::default()));
    let prepared = super::super::super::encode::prepare_solver(&text, control, usize::MAX).unwrap();
    let source = prepared.solver.theory().datatype();
    let mut plugin = DatatypePlugin::new(source.id, source.input.clone());
    plugin.terms = source.terms.clone();
    plugin
}

fn named(input: &Input, name: &str) -> IrId {
    input
        .terms
        .iter()
        .find(|term| {
            matches!(term.operator, Operator::Apply(declaration)
                if input.context.declaration(declaration).unwrap().name == name)
        })
        .unwrap()
        .id
}

fn constructor(input: &Input, kind: usize, arguments: &[IrId]) -> usize {
    input
        .constructors
        .iter()
        .position(|ctor| ctor.constructor_index == kind && ctor.arguments == arguments)
        .unwrap()
}

const TESTED: &str =
    "(declare-const c C)(declare-const x N)(assert (not ((_ is r) c)))(assert (not ((_ is z) x)))";

const CHAIN: &str =
    "(declare-const x N)(declare-const y N)(assert (distinct x (s y)))(assert (distinct y z))";

#[test]
fn joined_classes_report_the_constructors_of_a_clash_once() {
    let mut plugin = detached(CHAIN);
    let plugin = &mut plugin;
    plugin.prepare_watch();
    let input = plugin.input.clone();
    let (x, y) = (named(&input, "x"), named(&input, "y"));
    let z = constructor(&input, 0, &[]);
    let sy = constructor(&input, 1, &[y]);
    let node = |id: IrId| plugin.terms[&id].node;
    let (x, z_node, sy_node) = (
        node(x),
        node(input.constructors[z].id),
        node(input.constructors[sy].id),
    );
    assert_eq!(plugin.join(x, sy_node).clash, None);
    assert_eq!(plugin.join(x, sy_node).clash, None);
    assert_eq!(plugin.join(z_node, x).clash, Some((z, sy)));
    assert_eq!(plugin.join(z_node, sy_node).clash, None);
    assert_eq!(plugin.find(z_node), plugin.find(sy_node));
}

#[test]
fn unions_sizes_and_labels_restore_level_by_level() {
    let mut plugin = detached(CHAIN);
    let plugin = &mut plugin;
    plugin.prepare_watch();
    let input = plugin.input.clone();
    let (x, y) = (named(&input, "x"), named(&input, "y"));
    let z = constructor(&input, 0, &[]);
    let sy = constructor(&input, 1, &[y]);
    let node = |id: IrId| plugin.terms[&id].node;
    let (x, y, z_node, sy_node) = (
        node(x),
        node(y),
        node(input.constructors[z].id),
        node(input.constructors[sy].id),
    );
    plugin.watch_push_level();
    assert_eq!(plugin.join(x, y).clash, None);
    plugin.watch_push_level();
    assert_eq!(plugin.join(sy_node, x).clash, None);
    assert_eq!(plugin.class_label(plugin.find(y)), Some(sy));
    assert_eq!(plugin.watch.size[&plugin.find(y)], 3);
    plugin.watch_push_level();
    assert_eq!(plugin.join(z_node, y).clash, Some((z, sy)));
    plugin.watch_pop_levels(1);
    assert_ne!(plugin.find(z_node), plugin.find(x));
    assert_eq!(plugin.class_label(plugin.find(z_node)), Some(z));
    assert_eq!(plugin.join(y, z_node).clash, Some((sy, z)));
    plugin.watch_pop_levels(1);
    assert_eq!(plugin.find(x), plugin.find(y));
    assert_ne!(plugin.find(sy_node), plugin.find(x));
    assert_eq!(plugin.class_label(plugin.find(x)), None);
    assert_eq!(plugin.watch.size[&plugin.find(x)], 2);
    plugin.watch_pop_levels(1);
    assert_ne!(plugin.find(x), plugin.find(y));
    assert!(plugin.watch.size.values().all(|&size| size == 1));
    assert!(plugin.watch.trail.is_empty() && plugin.watch.limits.is_empty());
}

#[test]
fn false_testers_count_to_the_last_open_case_and_restore() {
    let mut plugin = detached(TESTED);
    let plugin = &mut plugin;
    plugin.prepare_watch();
    let input = plugin.input.clone();
    let base = |id: IrId| input.bases.iter().position(|base| base.id == id).unwrap();
    let (c, x) = (base(named(&input, "c")), base(named(&input, "x")));
    assert_eq!(input.bases[c].choices.len(), 3);
    plugin.watch_push_level();
    assert!(!plugin.count_false(c));
    plugin.prepare_watch();
    assert!(plugin.count_false(c));
    assert!(plugin.count_false(x));
    plugin.watch_push_level();
    assert!(plugin.count_false(c));
    plugin.watch_pop_levels(1);
    assert_eq!(plugin.watch.false_testers[c], 2);
    plugin.watch_pop_levels(1);
    assert_eq!(plugin.watch.false_testers[c], 0);
    assert_eq!(plugin.watch.false_testers[x], 0);
}

#[test]
fn every_tester_is_indexed_by_its_base_and_case() {
    let mut plugin = detached(TESTED);
    let plugin = &mut plugin;
    plugin.prepare_watch();
    let input = plugin.input.clone();
    let mut count = 0;
    for (index, base) in input.bases.iter().enumerate() {
        for (case, choice) in base.choices.iter().enumerate() {
            assert_eq!(plugin.watch.choices[&choice.tester], (index, case));
            count += 1;
        }
    }
    assert_eq!(plugin.watch.choices.len(), count);
    assert!(count >= 5);
    for (index, constructor) in input.constructors.iter().enumerate() {
        let label = plugin.watch.constructors[&plugin.terms[&constructor.id].node];
        assert_eq!(
            input.constructors[label].id, constructor.id,
            "constructor {index}"
        );
    }
}

#[test]
fn a_class_gaining_a_constructor_names_the_uses_of_its_new_members() {
    let mut plugin = detached(
        "(declare-const x N)(declare-const y N)(assert (or (= x y) ((_ is z) x)))(assert (distinct y (s z)))",
    );
    let plugin = &mut plugin;
    plugin.prepare_watch();
    let input = plugin.input.clone();
    let (x, y) = (named(&input, "x"), named(&input, "y"));
    let z = constructor(&input, 0, &[]);
    let sz = constructor(&input, 1, &[input.constructors[z].id]);
    let node = |id: IrId| plugin.terms[&id].node;
    let (x, y, z_node, sz_node) = (
        node(x),
        node(y),
        node(input.constructors[z].id),
        node(input.constructors[sz].id),
    );
    let tester = input
        .testers
        .iter()
        .position(|tester| plugin.terms[&tester.argument].node == x)
        .unwrap();
    let x_uses = plugin.watch.uses[&x].len();
    let y_uses = plugin.watch.uses[&y].len();
    assert!(x_uses >= 2 && y_uses >= 1);
    assert_eq!(plugin.join(x, y), Joined::default());
    let joined = plugin.join(sz_node, y);
    let (root, count) = joined.labelled.unwrap();
    assert_eq!(joined.clash, None);
    assert_eq!(count, x_uses + y_uses);
    let named_uses = &plugin.watch.uses[&root][..count];
    assert!(named_uses
        .iter()
        .any(|item| matches!(item, Use::Tester(index) if *index == tester)));
    let root = plugin.find(x);
    let before = plugin.watch.uses[&root].len();
    plugin.watch_push_level();
    let joined = plugin.join(z_node, x);
    assert_eq!(joined.labelled, None);
    assert_eq!(joined.clash, Some((z, sz)));
    plugin.watch_pop_levels(1);
    assert_eq!(plugin.watch.uses[&root].len(), before);
}

#[test]
fn a_join_moves_the_child_list_without_copying_it() {
    let mut plugin = detached(CHAIN);
    let plugin = &mut plugin;
    plugin.prepare_watch();
    let input = plugin.input.clone();
    let (x, y) = (named(&input, "x"), named(&input, "y"));
    let (x, y) = (plugin.terms[&x].node, plugin.terms[&y].node);
    assert!(!plugin.watch.uses[&x].is_empty() && !plugin.watch.uses[&y].is_empty());
    // A first join and its undo size every map, the trail and the parent's list.
    plugin.watch_push_level();
    plugin.join(x, y);
    plugin.watch_pop_levels(1);
    plugin.watch_push_level();
    let allocations = crate::engine::sat::tests::measured_allocations(|| {
        plugin.join(x, y);
    });
    plugin.watch_pop_levels(1);
    assert_eq!(allocations, 0);
}

#[test]
fn a_labelling_merge_reads_stored_literals_and_sets_its_list_aside_without_copying() {
    let text = super::super::super::tests::source(
        "(declare-datatype N ((z) (s (p N))))",
        "(declare-const x N)(declare-const y N)(declare-const w N)(assert (= x (s y)))(assert (or (= x w) (= w z)))(assert (or (= y w) (= x z)))(assert (or ((_ is z) w) ((_ is s) y)))(assert (or ((_ is z) x) ((_ is s) w)))",
    );
    work::reset();
    let mut status = None;
    crate::engine::sat::tests::measured_allocations(|| {
        status = Some(super::super::super::solve_str(&text).unwrap().status);
    });
    assert!(matches!(status, Some("sat" | "unsat")), "{status:?}");
    assert!(work::USES.with(std::cell::Cell::get) > 0);
    assert_eq!(work::LOOKUPS.with(std::cell::Cell::get), 0);
    assert_eq!(work::SET_ASIDE_ALLOCATIONS.with(std::cell::Cell::get), 0);
}
