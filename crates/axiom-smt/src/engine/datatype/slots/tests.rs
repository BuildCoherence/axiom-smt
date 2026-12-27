use std::rc::Rc;

use crate::certify::UnsatEvidenceLevel;
use crate::check_control::CheckControl;
use crate::definition::define_fun;
use crate::engine::datatype::bridge;
use crate::engine::hash::FxHashMap;
use crate::query::{CheckLimits, QuerySnapshot};
use crate::reader::{ReadOutcome, SExpr, SExprKind, SExprReader};
use crate::session::Session;
use crate::term::{Declaration, Operator, Term};

use super::{admit, bind, reduce, solve, Admitted, Refusal, Refused, SlotBound, Slotted};
use super::{SortShape, SLOT_UNSAT_EVIDENCE};

const UNSAT_STILL: &str = include_str!(
    "../../../../tests/fixtures/dt-slots/blocksworld_from_0_1_3_to_1_1_2_negated_goal_bmc_0.smt2"
);
const UNSAT_STEP: &str = include_str!(
    "../../../../tests/fixtures/dt-slots/blocksworld_from_0_2_1_to_3_0_0_negated_goal_bmc_1.smt2"
);
const SAT_STEP: &str = include_str!(
    "../../../../tests/fixtures/dt-slots/blocksworld_from_1_1_0_to_1_0_1_negated_goal_bmc_1.smt2"
);

/// Each counterexample, SAT but UNSAT under a naive reduction, and the refusal it meets.
const CRITIQUE: [(&str, &str, &str); 14] = [
    (
        "A",
        include_str!("../../../../tests/fixtures/dt-slots/critique-A.smt2"),
        "S6 a ground list taller than the bound",
    ),
    (
        "B",
        include_str!("../../../../tests/fixtures/dt-slots/critique-B.smt2"),
        "S7 a list term outside places and ground lists",
    ),
    (
        "C4",
        include_str!("../../../../tests/fixtures/dt-slots/critique-C4.smt2"),
        "S7 a free place is observed",
    ),
    (
        "Crec",
        include_str!("../../../../tests/fixtures/dt-slots/critique-Crec.smt2"),
        "S6 a ground list taller than the bound",
    ),
    (
        "D",
        include_str!("../../../../tests/fixtures/dt-slots/critique-D.smt2"),
        "S6 cyclic steps",
    ),
    (
        "E",
        include_str!("../../../../tests/fixtures/dt-slots/critique-E.smt2"),
        "S5 a pushed element without its pop",
    ),
    (
        "F",
        include_str!("../../../../tests/fixtures/dt-slots/critique-F.smt2"),
        "S6 a ground list taller than the bound",
    ),
    (
        "G",
        include_str!("../../../../tests/fixtures/dt-slots/critique-G.smt2"),
        "S6 a ground list taller than the bound",
    ),
    (
        "H",
        include_str!("../../../../tests/fixtures/dt-slots/critique-H.smt2"),
        "S6 cyclic steps",
    ),
    (
        "K1",
        include_str!("../../../../tests/fixtures/dt-slots/critique-K1.smt2"),
        "S6 a ground list taller than the bound",
    ),
    (
        "K2",
        include_str!("../../../../tests/fixtures/dt-slots/critique-K2.smt2"),
        "S7 a free place is observed",
    ),
    (
        "K3",
        include_str!("../../../../tests/fixtures/dt-slots/critique-K3.smt2"),
        "S7 a list selector outside a guarded step leaf",
    ),
    (
        "K4",
        include_str!("../../../../tests/fixtures/dt-slots/critique-K4.smt2"),
        "S7 a free place is observed",
    ),
    (
        "MC2",
        include_str!("../../../../tests/fixtures/dt-slots/critique-MC2.smt2"),
        "S6 a ground list taller than the bound",
    ),
];

fn control() -> Rc<CheckControl> {
    Rc::new(CheckControl::new(&CheckLimits::default()))
}

fn source(text: &str) -> bridge::Input {
    bridge::source(text).unwrap()
}

fn admission(text: &str) -> Result<Admitted, Refusal> {
    let input = source(text);
    match admit(
        &input.context,
        &input.signature,
        &input.assertions,
        &control(),
    ) {
        Ok(admitted) => {
            check_equality_variants(text, &admitted);
            Ok(admitted)
        }
        Err(Refused::Shape(refusal)) => Err(refusal),
        Err(Refused::Stopped(reason)) => panic!("stopped: {reason:?}"),
        Err(Refused::Internal(reason)) => panic!("internal: {reason}"),
    }
}

fn refusal(text: &str) -> String {
    admission(text).unwrap_err().label()
}

/// The status of a slot run, its bound when it decided UNSAT, and the fallback reason.
fn outcome(text: &str) -> (&'static str, Option<SlotBound>, Option<String>) {
    match solve(source(text), control()).unwrap() {
        Slotted::Decided(run, _) => (run.status, run.proof.slots, None),
        Slotted::Fallback(_, reason) => ("fallback", None, Some(reason)),
    }
}

fn once(text: &str, old: &str, new: &str) -> String {
    assert_eq!(text.matches(old).count(), 1, "{old}");
    text.replacen(old, new, 1)
}

fn equality_variants(text: &str) -> Vec<String> {
    fn render(node: &SExpr, text: &str, selected: Option<usize>, index: &mut usize) -> String {
        match &node.kind {
            SExprKind::Atom(_) => text[node.span.start..node.span.end].to_owned(),
            SExprKind::List(children) => {
                let mut parts: Vec<String> = children
                    .iter()
                    .map(|child| render(child, text, selected, index))
                    .collect();
                if parts.first().is_some_and(|head| head == "=") && parts.len() >= 3 {
                    let current = *index;
                    *index += 1;
                    if selected.is_none_or(|selected| selected == current) {
                        parts[1..].reverse();
                    }
                }
                format!("({})", parts.join(" "))
            }
        }
    }
    let mut reader = SExprReader::new("equality-variants.smt2");
    reader.feed(text.as_bytes()).unwrap();
    reader.finish();
    let mut forms = Vec::new();
    while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
        forms.push(form);
    }
    let mut count = 0;
    let all = forms
        .iter()
        .map(|form| render(form, text, None, &mut count))
        .collect::<Vec<_>>()
        .join("\n");
    let mut variants = vec![all];
    for selected in 0..count {
        let mut index = 0;
        variants.push(
            forms
                .iter()
                .map(|form| render(form, text, Some(selected), &mut index))
                .collect::<Vec<_>>()
                .join("\n"),
        );
    }
    variants
}

fn check_equality_variants(text: &str, admitted: &Admitted) {
    let expected = outcome(text).0;
    for variant in equality_variants(text) {
        let input = source(&variant);
        let other = match admit(
            &input.context,
            &input.signature,
            &input.assertions,
            &control(),
        ) {
            Ok(other) => other,
            Err(Refused::Shape(reason)) => panic!("{}\n{variant}", reason.label()),
            _ => panic!("variant admission failed"),
        };
        assert_eq!((other.bound, other.steps), (admitted.bound, admitted.steps));
        assert!(other.steps == 0 || !other.leaves.is_empty());
        assert_eq!(outcome(&variant).0, expected, "{variant}");
    }
}

#[test]
fn every_admitted_case_preserves_swapped_equalities() {
    for text in [UNSAT_STILL, UNSAT_STEP, SAT_STEP] {
        assert!(admission(text).is_ok());
    }
}

#[test]
fn official_scrambling_preserves_slot_admission_and_decision() {
    let scrambled =
        include_str!("../../../../tests/fixtures/dt-slots/blocksworld_step_scrambled.smt2");
    let admitted = admission(scrambled).unwrap();
    assert_eq!((admitted.bound, admitted.steps), (3, 1));
    let (status, bound, reason) = outcome(scrambled);
    assert_eq!(status, "unsat", "{reason:?}");
    assert_eq!(bound.map(|bound| (bound.bound, bound.steps)), Some((3, 1)));
    assert!(admitted
        .leaves
        .iter()
        .any(|leaf| leaf.destination_side == 0));
    assert!(admitted
        .leaves
        .iter()
        .any(|leaf| leaf.destination_side == 1));
}

#[test]
fn leaf_bindings_refuse_missing_changed_and_third_orientations() {
    let input = source(UNSAT_STEP);
    let control = control();
    let admitted = admit(
        &input.context,
        &input.signature,
        &input.assertions,
        &control,
    )
    .unwrap_or_else(|_| panic!("admitted"));
    assert!(!admitted.leaves.is_empty());
    let mut missing = admitted.clone();
    missing.leaves.clear();
    let reduction =
        reduce::reduce(&input, &admitted, &control).unwrap_or_else(|_| panic!("reduced"));
    assert!(bind::check(
        &input,
        &missing,
        &reduction.snapshot,
        reduction.cut.as_ref(),
        &control
    )
    .is_err());
    for leaf in &admitted.leaves {
        assert!(bind::check_leaf_binding(&input, leaf).is_ok());
        let mut third = leaf.clone();
        third.destination_side = 2;
        assert!(bind::check_leaf_binding(&input, &third).is_err());
        let mut changed = leaf.clone();
        changed.value = admitted
            .leaves
            .iter()
            .map(|leaf| leaf.destination)
            .find(|&term| term != leaf.value)
            .unwrap();
        assert!(bind::check_leaf_binding(&input, &changed).is_err());
    }
}

#[test]
fn copy_only_chains_ignore_assertion_and_equality_order() {
    let header = "(set-logic QF_DT)(declare-datatypes ((E 0)) (((A) (B))))
        (declare-datatypes ((L 0)) (((cons (hd E) (tl L)) (nil))))
        (declare-datatypes ((R 0)) (((mk (p L) (q L)))))
        (declare-fun s0 () R)(declare-fun s1 () R)(declare-fun s2 () R)(declare-fun s3 () R)
        (declare-fun c () E)(assert (= (p s0) (cons A nil)))(assert (= (q s0) nil))";
    let mut assertions = Vec::new();
    for step in 1..=3 {
        for field in ["p", "q"] {
            assertions.push(format!("(assert (ite (= c A) (= ({field} s{step}) ({field} s{})) (= ({field} s{step}) ({field} s{}))))", step - 1, step - 1));
        }
    }
    for reverse in [false, true] {
        if reverse {
            assertions.reverse();
        }
        let script = format!("{header}{}(check-sat)", assertions.join(""));
        let admitted = admission(&script).unwrap();
        assert_eq!((admitted.bound, admitted.steps), (1, 3));
    }
}

#[test]
fn blocksworld_is_admitted_with_its_conserved_bound() {
    let still = admission(UNSAT_STILL).unwrap();
    assert_eq!((still.bound, still.steps), (4, 0));
    let step = admission(UNSAT_STEP).unwrap();
    assert_eq!((step.bound, step.steps), (3, 1));
    assert_eq!(
        step.shapes
            .iter()
            .filter(|shape| matches!(shape, SortShape::List { .. }))
            .count(),
        1
    );
    let sat = admission(SAT_STEP).unwrap();
    assert_eq!((sat.bound, sat.steps), (2, 1));
}

#[test]
fn every_counterexample_is_refused_by_its_rule() {
    for (name, text, rule) in CRITIQUE {
        assert_eq!(refusal(text), rule, "{name}");
    }
}

#[test]
fn no_counterexample_is_decided_unsat() {
    for (name, text, _) in CRITIQUE {
        let (status, _, _) = outcome(text);
        assert_eq!(status, "fallback", "{name}");
    }
}

/// One list `p` and one Boolean `f` per record; `p s0` is the ground root `[A]`, so N = 1.
const RECORD_WITH_FLAG: &str = "(set-logic QF_DT)
(declare-datatypes ((E 0)) (((A) (B))))
(declare-datatypes ((L 0)) (((cons (hd E) (tl L)) (nil))))
(declare-datatypes ((R 0)) (((mk (p L) (f Bool)))))
(declare-fun s0 () R)
(declare-fun s1 () R)
(declare-fun x () L)
(declare-fun c () E)
(assert (= (p s0) (cons A nil)))
";

fn with_flag(assertions: &str) -> String {
    format!("{RECORD_WITH_FLAG}{assertions}\n(check-sat)\n")
}

#[test]
fn every_term_a_reading_passes_over_is_observed_elsewhere() {
    let refused = [
        // A non-list argument of a record constructor, each side of a record equality.
        (
            "(assert (= s1 (mk (p s0) (= x nil))))",
            "S7 a free place is observed",
        ),
        (
            "(assert (= (mk (p s0) (= x nil)) s1))",
            "S7 a free place is observed",
        ),
        // A list argument of a record constructor that is not a place.
        (
            "(assert (= (mk (p s0) true) (mk (cons A (cons A nil)) true)))",
            "S6 a ground list taller than the bound",
        ),
        // A non-list node of an observation: its list arguments are read at their own nodes.
        (
            "(assert (or (f s1) (= (cons A (cons A nil)) (p s0))))",
            "S6 a ground list taller than the bound",
        ),
        // A record argument that is not a constant is read whole at its own node.
        (
            "(assert (f (ite (f s0) s0 s1)))",
            "S7 a free place is observed",
        ),
        // Every guard of a step definition is an atom, whichever leaf it selects.
        (
            "(assert (ite (= (hd (p s0)) A) (= (p s1) (p s0)) (= (p s1) nil)))",
            "S4 guard atom outside enumeration equality and tester",
        ),
    ];
    for (assertion, rule) in refused {
        assert_eq!(refusal(&with_flag(assertion)), rule, "{assertion}");
    }
    // A record constant's Boolean field is a value the reduction keeps, and a leaf no guard case
    // selects is selected by no model.
    let decided = [
        (
            "(assert (= s1 s0))(assert (f s0))(assert (not (f s1)))",
            0,
            "unsat",
        ),
        ("(assert (= s1 s0))(assert (f s0))(assert (f s1))", 0, "sat"),
        (
            "(assert (ite (and (= c A) (= c B)) (= (p s1) (tl (tl (p s0)))) (= (p s1) (p s0))))\
             (assert ((_ is nil) (p s1)))",
            1,
            "unsat",
        ),
        (
            "(assert (ite (and (= c A) (= c B)) (= (p s1) (tl (tl (p s0)))) (= (p s1) (p s0))))\
             (assert ((_ is cons) (p s1)))(assert (or (f s0) (f s1)))",
            1,
            "sat",
        ),
    ];
    for (assertions, steps, status) in decided {
        let script = with_flag(assertions);
        let admitted = admission(&script).unwrap();
        assert_eq!((admitted.bound, admitted.steps), (1, steps), "{assertions}");
        let (decided, _, reason) = outcome(&script);
        assert_eq!(decided, status, "{assertions}: {reason:?}");
    }
}

#[test]
fn a_chained_equality_in_a_guard_is_read_as_its_binary_equalities() {
    // `(= c mv idle)` is `(and (= c mv) (= mv idle))`, false under every assignment: with it read
    // as `(= c mv)` the step would pass, and read exactly it exposes the push without a pop.
    let (_, text, _) = CRITIQUE[5];
    let short = once(text, "(cons A (cons A nil))))", "(cons A nil)))");
    assert_eq!(refusal(&short), "S5 a pushed element without its pop");
    let misread = short
        .replace("(= c0 mv idle)", "(= c0 mv)")
        .replace("(= c1 mv idle)", "(= c1 mv)");
    assert!(admission(&misread).is_ok(), "{:?}", admission(&misread));
}

#[test]
fn a_record_compared_whole_observes_its_free_fields() {
    let (_, text, _) = CRITIQUE[3];
    let short = once(
        text,
        "(mk (cons A (cons A nil)) nil)",
        "(mk (cons A nil) nil)",
    );
    assert_eq!(refusal(&short), "S7 a free place is observed");
}

#[test]
fn mutants_of_an_admitted_script_meet_the_rule_they_break() {
    let cases = [
        (
            "(let ((?x164 (rest ?x43)))",
            "(let ((?x164 ?x43))",
            "S5 a pushed element without its pop",
        ),
        (
            "(let (($x188 ((_ is stack ) ?x43)))",
            "(let (($x188 true))",
            "S5 tail of a possibly empty place",
        ),
        (
            "(stack (top ?x48) ?x43)",
            "(stack A ?x43)",
            "S4 pushed element is not the top of a place",
        ),
    ];
    for (old, new, rule) in cases {
        assert_eq!(refusal(&UNSAT_STEP.replacen(old, new, 1)), rule, "{new}");
    }
    let goal =
        |extra: &str| UNSAT_STEP.replacen("(check-sat)", &format!("{extra}\n(check-sat)"), 1);
    assert_eq!(
        refusal(&goal(
            "(declare-fun zz () Record_left_center_right)(assert ((_ is stack) (left zz)))"
        )),
        "S7 a free place is observed"
    );
    assert_eq!(
        refusal(&goal("(assert (= (top (left s__)) A))")),
        "S7 a list selector outside a guarded step leaf"
    );
    assert_eq!(
        refusal(&goal("(declare-fun g (Tower) Tower)").replace("QF_DT", "QF_UFDT")),
        "S2 function with arguments"
    );
    assert_eq!(
        refusal(&goal("(declare-fun e () Enum_A_B_C)(assert (ite (= e A) (= (left s__) empty) (= (left s__) empty)))")),
        "S4 place defined twice"
    );
    assert_eq!(
        refusal(&UNSAT_STEP.replacen(
            "(let (($x183 ((_ is stack ) ?x48)))",
            "(let (($x183 true))",
            1
        )),
        "S5 head of a possibly empty place"
    );
    assert_eq!(
        refusal(&once(
            UNSAT_STEP,
            "(let (($x204 (= ?x165 ?x46)))",
            "(let (($x204 (= ?x165 (left s_))))"
        )),
        "S5 next places not one-to-one on previous places"
    );
    assert_eq!(
        refusal(&goal("(assert (= (left s_tmp_) (stack A empty)))")),
        "S3 one class with two ground heights"
    );
    let taller = once(UNSAT_STEP, "(= ?x66 empty)", "(= ?x66 (stack A empty))");
    assert_eq!(admission(&taller).unwrap().bound, 4);
}

#[test]
fn admission_rests_on_the_shape_not_the_names() {
    let mut renamed = UNSAT_STEP.to_owned();
    for (old, new) in [
        ("Record_left_center_right", "Cfg"),
        ("Tower", "Pile"),
        ("(stack ", "(put "),
        ("(_ is stack )", "(_ is put )"),
        ("empty", "bare"),
        ("(top ", "(hd "),
        ("(rest ", "(tl "),
    ] {
        renamed = renamed.replace(old, new);
    }
    let admitted = admission(&renamed).unwrap();
    assert_eq!((admitted.bound, admitted.steps), (3, 1));
}

#[test]
fn the_reduction_is_bound_to_the_original() {
    for text in [UNSAT_STILL, UNSAT_STEP, SAT_STEP] {
        let input = source(text);
        let control = control();
        let admitted = admit(
            &input.context,
            &input.signature,
            &input.assertions,
            &control,
        )
        .unwrap_or_else(|_| panic!("admitted"));
        let Ok(reduction) = reduce::reduce(&input, &admitted, &control) else {
            panic!("reduced");
        };
        match bind::check(
            &input,
            &admitted,
            &reduction.snapshot,
            reduction.cut.as_ref(),
            &control,
        ) {
            Ok(()) => {}
            Err(Refused::Internal(reason)) => panic!("{reason}"),
            Err(Refused::Shape(refusal)) => panic!("{}", refusal.label()),
            Err(Refused::Stopped(reason)) => panic!("{reason:?}"),
        }
    }
}

#[test]
fn the_binding_refuses_the_reduction_of_another_bound() {
    let input = source(UNSAT_STEP);
    let control = control();
    let admitted = admit(
        &input.context,
        &input.signature,
        &input.assertions,
        &control,
    )
    .unwrap_or_else(|_| panic!("admitted"));
    let lowered = Admitted {
        bound: admitted.bound - 1,
        ..admitted.clone()
    };
    let Ok(reduction) = reduce::reduce(&input, &lowered, &control) else {
        panic!("reduced");
    };
    assert!(bind::check(
        &input,
        &admitted,
        &reduction.snapshot,
        reduction.cut.as_ref(),
        &control
    )
    .is_err());
}

#[test]
fn transfer_bound_allows_every_shortest_three_element_plan() {
    use std::collections::{HashMap, VecDeque};
    type Stacks = [Vec<Declaration>; 3];
    fn distances(start: Stacks) -> HashMap<Stacks, usize> {
        let mut seen = HashMap::from([(start.clone(), 0)]);
        let mut queue = VecDeque::from([start]);
        while let Some(state) = queue.pop_front() {
            let distance = seen[&state];
            for i in 0..3 {
                for j in 0..3 {
                    if i == j || state[i].is_empty() {
                        continue;
                    }
                    let mut next = state.clone();
                    let item = next[i].remove(0);
                    next[j].insert(0, item);
                    if !seen.contains_key(&next) {
                        seen.insert(next.clone(), distance + 1);
                        queue.push_back(next);
                    }
                }
            }
        }
        seen
    }
    let mut pair = admission(UNSAT_STEP).unwrap().transfers.unwrap();
    assert!(pair.too_far());
    let starts = distances(pair.start.clone());
    assert_eq!(starts.len(), 60);
    let control = control();
    let mut removed_successor = false;
    for start in starts.into_keys() {
        pair.start = start.clone();
        for (goal, steps) in distances(start) {
            pair.goal = goal;
            pair.steps = steps;
            assert!(!pair.too_far());
            for limit in 0..=steps {
                pair.steps = limit;
                assert_eq!(
                    pair.too_far(),
                    bind::incompatible(&pair.start, &pair.goal, limit)
                );
                let search = pair
                    .search(&control)
                    .unwrap_or_else(|_| panic!("transfer search"));
                assert_eq!(
                    pair.too_far() || matches!(search, super::TransferSearch::Cut(_)),
                    limit < steps
                );
                if limit == steps && limit > 1 {
                    let super::TransferSearch::Plan(heights) = search else {
                        panic!("missing shortest plan")
                    };
                    assert_eq!(heights.len() + 1, steps);
                    let mut actual = pair.start.clone();
                    for lengths in heights
                        .into_iter()
                        .chain([pair.goal.each_ref().map(Vec::len)])
                    {
                        let i = (0..3).find(|&i| actual[i].len() > lengths[i]).unwrap();
                        let j = (0..3).find(|&i| actual[i].len() < lengths[i]).unwrap();
                        let top = actual[i].remove(0);
                        actual[j].insert(0, top);
                    }
                    assert_eq!(actual, pair.goal);
                } else if let super::TransferSearch::Cut(mut states) = search {
                    let validate = |cut: &super::TransferCut| {
                        bind::check_cut(cut, &pair.start, &pair.goal, limit, &control).is_ok()
                    };
                    assert!(validate(&states));
                    assert!(
                        bind::check_cut(&states, &pair.goal, &pair.start, limit, &control).is_ok()
                    );
                    if !removed_successor && states.len() > 1 {
                        let missing = states.keys().find(|s| **s != pair.start).unwrap().clone();
                        states.remove(&missing);
                        assert!(!validate(&states));
                        removed_successor = true;
                    } else {
                        states.insert(pair.start.clone(), limit + 1);
                        assert!(!validate(&states));
                        states.insert(pair.start.clone(), limit);
                        states.insert(pair.goal.clone(), 0);
                        assert!(!validate(&states));
                    }
                }
            }
        }
    }
    assert!(removed_successor);
}

#[test]
fn an_abstract_path_blocked_by_guards_cannot_refute_a_satisfiable_script() {
    let mut text = String::from(
        "(set-logic QF_DT)
        (declare-datatypes ((E 0)) (((A) (B) (C))))
        (declare-datatypes ((L 0)) (((cons (hd E) (tl L)) (nil))))
        (declare-datatypes ((R 0)) (((mk (p L) (q L) (r L)))))
        (declare-fun a () R)(declare-fun b () R)(declare-fun c () R)
        (declare-fun guard () E)(assert (= guard B))
        (assert (= (p a) (cons A (cons B nil))))
        (assert (= (q a) nil))(assert (= (r a) nil))",
    );
    for (before, after) in [("a", "b"), ("b", "c")] {
        // Both possible transfers are disabled by the asserted guard.
        let pop = format!("(and (or (= guard A) (= guard C)) ((_ is cons) (p {before})))");
        text.push_str(&format!(
            "(assert (ite {pop}
            (= (p {after}) (tl (p {before}))) (= (p {after}) (p {before}))))"
        ));
        for (field, action) in [("q", "A"), ("r", "C")] {
            text.push_str(&format!(
                "(assert (ite (and (= guard {action}) ((_ is cons) (p {before})))
                (= ({field} {after}) (cons (hd (p {before})) ({field} {before})))
                (= ({field} {after}) ({field} {before}))))"
            ));
        }
    }
    text.push_str(
        "(assert (not (and (= (p c) nil)
        (= (q c) (cons B (cons A nil))) (= (r c) nil))))(check-sat)",
    );
    let input = source(&text);
    let admitted = admit(
        &input.context,
        &input.signature,
        &input.assertions,
        &control(),
    )
    .unwrap_or_else(|_| panic!("admission"));
    assert_eq!(admitted.transfers.as_ref().unwrap().steps, 2);
    let reduced =
        reduce::reduce(&input, &admitted, &control()).unwrap_or_else(|_| panic!("reduction"));
    let guided = reduced
        .guided
        .as_ref()
        .expect("two moves via an intermediate height");
    let (answer, _) = super::solve_reduced(guided, &control(), &mut Default::default());
    assert!(matches!(answer, super::EngineAnswer::Unsat(_)));
    assert_eq!(outcome(&text).0, "sat");
}

#[test]
fn a_whole_stack_permutation_is_not_a_single_element_transfer() {
    let text = "(set-logic QF_DT)
        (declare-datatypes ((E 0)) (((A) (B))))
        (declare-datatypes ((L 0)) (((cons (hd E) (tl L)) (nil))))
        (declare-datatypes ((R 0)) (((mk (p L) (q L) (r L)))))
        (declare-fun s () R)(declare-fun t () R)(declare-fun c () E)
        (assert (= (p s) (cons A (cons B nil))))
        (assert (= (q s) nil))(assert (= (r s) nil))
        (assert (ite (= c A) (= (p t) (q s)) (= (p t) (p s))))
        (assert (ite (= c A) (= (q t) (p s)) (= (q t) (q s))))
        (assert (ite (= c A) (= (r t) (r s)) (= (r t) (r s))))
        (assert (and (= (p t) nil) (= (q t) (cons A (cons B nil))) (= (r t) nil)))
        (check-sat)";
    assert!(admission(text).unwrap().transfers.is_none());
    assert_eq!(outcome(text).0, "sat");
}

#[test]
fn endpoint_constraints_must_match_the_checked_snapshot() {
    let input = source(UNSAT_STEP);
    let control = control();
    let admitted = admit(
        &input.context,
        &input.signature,
        &input.assertions,
        &control,
    )
    .unwrap_or_else(|_| panic!("admission"));
    let mut omitted = admitted.clone();
    omitted.transfers = None;
    let Ok(reduction) = reduce::reduce(&input, &omitted, &control) else {
        panic!("reduction")
    };
    assert!(bind::check(
        &input,
        &admitted,
        &reduction.snapshot,
        reduction.cut.as_ref(),
        &control
    )
    .is_err());
    assert!(bind::check(
        &input,
        &omitted,
        &reduction.snapshot,
        reduction.cut.as_ref(),
        &control
    )
    .is_err());
}

#[test]
fn blocksworld_unsat_and_sat_are_decided_by_the_slot_run() {
    let (status, bound, _) = outcome(UNSAT_STILL);
    assert_eq!(status, "unsat");
    let bound = bound.unwrap();
    assert_eq!((bound.bound, bound.steps), (4, 0));
    let checked = if cfg!(feature = "certify") {
        UnsatEvidenceLevel::Full
    } else {
        UnsatEvidenceLevel::Lemma
    };
    assert_eq!((bound.level, SLOT_UNSAT_EVIDENCE), (checked, checked));
    let (status, bound, _) = outcome(UNSAT_STEP);
    assert_eq!(
        (status, bound.map(|b| (b.bound, b.steps))),
        ("unsat", Some((3, 1)))
    );
    match solve(source(SAT_STEP), control()).unwrap() {
        Slotted::Decided(run, Some(accepted)) => {
            assert_eq!(run.status, "sat");
            assert!(run.model_evaluated);
            assert!(!accepted.model.constants.is_empty());
        }
        Slotted::Decided(run, None) => panic!("{} without a model", run.status),
        Slotted::Fallback(_, reason) => panic!("fallback: {reason}"),
    }
}

#[test]
fn a_refused_script_falls_back_with_its_input() {
    let text = "(set-logic QF_DT)(declare-datatype E ((a) (b)))(declare-const x E)(assert (= x a))(check-sat)";
    match solve(source(text), control()).unwrap() {
        Slotted::Fallback(Some(_), reason) => {
            assert_eq!(reason, "S1 no list sort (nothing to bound)")
        }
        _ => panic!("not a fallback with its input"),
    }
}

#[test]
fn a_match_in_a_step_leaf_is_refused_as_its_lowered_ite() {
    let lowered = once(
        UNSAT_STEP,
        "(let ((?x164 (rest ?x43)))",
        "(let ((?x164 (match ?x43 (((stack t r) r) (empty ?x43)))))",
    );
    assert_eq!(refusal(&lowered), "S4 leaf outside copy, pop and move");
}

#[test]
fn a_one_constructor_enumeration_reduces_without_distinct_and_lifts_its_model() {
    let (_, text, _) = CRITIQUE[1];
    let admitted_text = once(text, "(assert (not (= (left s) (stack A (left s)))))", "");
    assert_eq!(admission(&admitted_text).unwrap().bound, 1);
    match solve(source(&admitted_text), control()).unwrap() {
        Slotted::Decided(run, Some(_)) => assert_eq!(run.status, "sat"),
        Slotted::Decided(run, None) => panic!("{} without a model", run.status),
        Slotted::Fallback(_, reason) => panic!("fallback: {reason}"),
    }
}

#[test]
fn an_empty_initial_state_is_refused_for_its_zero_bound() {
    let text = "(set-logic QF_DT)(declare-datatypes ((E 0)) (((A) (B))))\
                (declare-datatypes ((L 0)) (((cons (hd E) (tl L)) (nil))))\
                (declare-datatypes ((R 0)) (((mk (p L) (q L)))))(declare-fun s () R)\
                (assert (= (p s) nil))(assert (= (q s) nil))(check-sat)";
    assert_eq!(refusal(text), "S6 a zero bound");
}

#[test]
fn a_step_reading_the_fields_of_two_results_is_refused() {
    let step = |next: &str, read: &str, act: &str| {
        format!(
            "(declare-fun {next} () R)\
             (assert (ite (= {act} mv) (= (p {next}) (p {read})) (= (p {next}) (p {read}))))\
             (assert (ite (= {act} mv) (= (q {next}) (q {read})) (= (q {next}) (q {read}))))"
        )
    };
    let text = format!(
        "(set-logic QF_DT)(declare-datatypes ((E 0)) (((A) (B))))\
         (declare-datatypes ((L 0)) (((cons (hd E) (tl L)) (nil))))\
         (declare-datatypes ((R 0)) (((mk (p L) (q L)))))(declare-datatypes ((Act 0)) (((mv) (idle))))\
         (declare-fun c0 () Act)(declare-fun c1 () Act)(declare-fun c2 () Act)\
         (declare-fun t0 () R)(declare-fun u0 () R)(declare-fun w () R)\
         (assert (= (p t0) (cons A nil)))(assert (= (q t0) nil))\
         (assert (= (p u0) nil))(assert (= (q u0) (cons B nil))){}{}\
         (assert (= (p w) (p t1)))(assert (= (q w) (q u1))){}(check-sat)",
        step("t1", "t0", "c0"),
        step("u1", "u0", "c1"),
        step("v", "w", "c2"),
    );
    assert_eq!(
        refusal(&text),
        "S6 a step reads a state that is neither ground nor one step's result"
    );
    let matched = text.replace("(assert (= (q w) (q u1)))", "(assert (= (q w) (q t1)))");
    assert_eq!(admission(&matched).unwrap().bound, 1);
}

#[test]
fn a_list_of_another_element_sort_is_refused() {
    let text = "(set-logic QF_DT)(declare-datatypes ((L 0)) (((cons (hd Bool) (tl L)) (nil))))\
                (declare-fun x () L)(assert (= x nil))(check-sat)";
    assert_eq!(refusal(text), "S1 list element not one enumeration");
}

#[test]
fn the_binding_refuses_a_query_with_another_assertion() {
    let control = control();
    let input = source(UNSAT_STEP);
    let admitted = admit(
        &input.context,
        &input.signature,
        &input.assertions,
        &control,
    )
    .unwrap_or_else(|_| panic!("admitted"));
    let longer = source(&UNSAT_STEP.replacen("(check-sat)", "(assert true)\n(check-sat)", 1));
    let Ok(reduction) = reduce::reduce(&longer, &admitted, &control) else {
        panic!("reduced");
    };
    assert!(bind::check(
        &input,
        &admitted,
        &reduction.snapshot,
        reduction.cut.as_ref(),
        &control
    )
    .is_err());
}

#[test]
fn a_step_reading_a_free_or_second_record_or_testing_a_term_is_refused() {
    let header = "(set-logic QF_DT)(declare-datatypes ((E 0)) (((A) (B))))\
                  (declare-datatypes ((L 0)) (((cons (hd E) (tl L)) (nil))))\
                  (declare-datatypes ((R 0)) (((mk (p L) (q L)))))\
                  (declare-datatypes ((Act 0)) (((mv) (idle))))(declare-fun c0 () Act)\
                  (declare-fun t0 () R)(declare-fun u0 () R)(declare-fun t1 () R)\
                  (assert (= (p t0) (cons A nil)))(assert (= (p u0) nil))(assert (= (q u0) nil))";
    let script = |q_t0: &str, p_guard: &str, q_source: &str| {
        format!(
            "{header}{q_t0}\
             (assert (ite {p_guard} (= (p t1) (p t0)) (= (p t1) (p t0))))\
             (assert (ite (= c0 mv) (= (q t1) (q {q_source})) (= (q t1) (q {q_source}))))(check-sat)"
        )
    };
    let grounded = "(assert (= (q t0) nil))";
    assert_eq!(
        admission(&script(grounded, "(= c0 mv)", "t0"))
            .unwrap()
            .bound,
        1
    );
    assert_eq!(
        refusal(&script("", "(= c0 mv)", "t0")),
        "S6 a step reads a free place"
    );
    assert_eq!(
        refusal(&script(grounded, "(= c0 mv)", "u0")),
        "S5 a step reads two records"
    );
    assert_eq!(
        refusal(&script(grounded, "(= (hd (p t0)) A)", "t0")),
        "S4 guard atom outside enumeration equality and tester"
    );
    assert_eq!(
        refusal(&script(grounded, "(= A (hd (p t0)))", "t0")),
        "S4 guard atom outside enumeration equality and tester"
    );
}

#[test]
fn the_binding_refuses_a_query_of_another_operator() {
    let control = control();
    let input = source(UNSAT_STEP);
    let admitted = admit(
        &input.context,
        &input.signature,
        &input.assertions,
        &control,
    )
    .unwrap_or_else(|_| panic!("admitted"));
    let other = source(&once(
        UNSAT_STEP,
        "(not (and $x247 $x224 $x236))",
        "(not (or $x247 $x224 $x236))",
    ));
    let Ok(reduction) = reduce::reduce(&other, &admitted, &control) else {
        panic!("reduced");
    };
    assert!(bind::check(
        &input,
        &admitted,
        &reduction.snapshot,
        reduction.cut.as_ref(),
        &control
    )
    .is_err());
}

#[test]
fn sort_and_class_mutants_meet_the_rule_they_break() {
    let goal =
        |extra: &str| UNSAT_STEP.replacen("(check-sat)", &format!("{extra}\n(check-sat)"), 1);
    let with_uninterpreted = |extra: &str| goal(extra).replace("QF_DT", "QF_UFDT");
    let mutants = [
        (
            goal("(declare-datatypes ((T 0)) (((node (l T) (r T)) (leaf))))"),
            "S1 recursive sort not a linear list",
        ),
        (
            goal("(declare-datatypes ((P 0)) (((pa (x Enum_A_B_C)) (pb (y Enum_A_B_C)))))"),
            "S1 sum of products",
        ),
        (
            with_uninterpreted("(declare-sort U 0)(declare-fun u () U)"),
            "S1 uninterpreted sort",
        ),
        (
            goal("(declare-datatypes ((N 0)) (((mkn (inner Record_left_center_right)))))"),
            "S1 nested record",
        ),
        (
            with_uninterpreted("(declare-sort U 0)(declare-datatypes ((M 0)) (((mkm (uf U)))))"),
            "S1 record field of another sort",
        ),
        (
            goal("(assert (= (left s__) (right s__)))"),
            "S4 class defined twice",
        ),
        (
            goal("(assert (= (left s__) empty))"),
            "S3 class both ground and defined",
        ),
        (
            once(
                UNSAT_STEP,
                "(ite $x192 $x206 (ite $x190 (= ?x168 (stack (top ?x43) ?x48)) (ite $x187 $x198 $x213)))",
                "true",
            ),
            "S5 step defines only some list fields",
        ),
    ];
    for (text, rule) in mutants {
        assert_eq!(refusal(&text), rule);
    }
}

#[test]
fn guard_and_leaf_mutants_meet_the_rule_they_break() {
    let declaring = |declarations: &str, old: &str, new: &str| {
        once(UNSAT_STEP, old, new).replacen(
            "(declare-fun s () Record_left_center_right)",
            &format!("{declarations}(declare-fun s () Record_left_center_right)"),
            1,
        )
    };
    let actions: String = (1..=5)
        .map(|index| {
            format!(
                "(declare-fun d{index} () Enum_left-to-center_left-to-right_center-to-left_center-to-right_right-to-left_right-to-center)"
            )
        })
        .collect();
    let mutants = [
        (
            declaring(
                &actions,
                "(let (($x190 (and (= c_ left-to-right) $x188)))\n (let (($x192 (and (= c_ left-to-center) $x188)))\n (ite $x192 $x195",
                "(let (($x190 (and (= c_ left-to-right) (= d1 left-to-right) (= d2 left-to-right) \
                 (= d3 left-to-right) (= d4 left-to-right) (= d5 left-to-right) $x188)))\n (let (($x192 (and (= c_ left-to-center) $x188)))\n (ite $x192 $x195",
            ),
            "S5 too many guard cases",
        ),
        (
            declaring(
                "(declare-fun lv () Tower)",
                "(let (($x188 ((_ is stack ) ?x43)))\n (let (($x190 (and (= c_ left-to-right) $x188)))\n (let (($x192 (and (= c_ left-to-center) $x188)))\n (ite $x192 $x195",
                "(let (($x188 ((_ is stack ) lv)))\n (let (($x190 (and (= c_ left-to-right) $x188)))\n (let (($x192 (and (= c_ left-to-center) $x188)))\n (ite $x192 $x195",
            ),
            "S5 a guard tests a bare list variable",
        ),
        (
            once(
                UNSAT_STEP,
                "(ite $x192 $x195 (ite $x190 $x195 $x217))",
                "(ite $x192 (= ?x163 empty) (ite $x190 $x195 $x217))",
            ),
            "S4 leaf outside copy, pop and move",
        ),
    ];
    for (text, rule) in mutants {
        assert_eq!(refusal(&text), rule);
    }
}

/// One defect a query rebuilt from a sound reduction carries.
#[derive(Clone, Copy, Debug)]
enum Defect {
    None,
    Assumption,
    UnknownSort,
    FunctionWithArguments,
    UnknownSymbol,
    AliasedSymbol,
    DroppedSymbol,
    DroppedArgument,
    Definition,
}

/// Rebuilds `snapshot` in a fresh session node by node in its post-order, with one defect.
fn rebuilt(snapshot: &QuerySnapshot, defect: Defect) -> QuerySnapshot {
    let mut session = Session::try_new().expect("a session");
    let mut sorts = FxHashMap::default();
    sorts.insert(snapshot.bool_sort(), session.bool_sort());
    assert_eq!(
        snapshot.live_sorts().count(),
        0,
        "a reduction declares no sort"
    );
    if let Defect::UnknownSort = defect {
        session.declare_sort("slot_extra").expect("a sort");
    }
    let mut booleans: Vec<(&str, Declaration)> = snapshot
        .live_declarations()
        .map(|(declaration, captured)| (captured.name.as_str(), declaration))
        .collect();
    // The first two symbols by name, all Booleans: the first is read as the second.
    booleans.sort_by_key(|&(name, _)| name);
    let (_, from) = booleans[0];
    let (_, to) = booleans[1];
    let table = snapshot.term_table();
    let mut declarations = FxHashMap::default();
    for (declaration, captured) in snapshot.live_declarations() {
        if matches!(defect, Defect::DroppedSymbol) && declaration == from {
            continue;
        }
        let result = sorts[&captured.result];
        let target = session
            .declare(captured.name.clone(), &[], result)
            .expect("a declaration");
        declarations.insert(declaration, target);
    }
    let bool_sort = session.bool_sort();
    match defect {
        Defect::FunctionWithArguments => {
            session
                .declare("slot_extra", &[bool_sort], bool_sort)
                .expect("a declaration");
        }
        Defect::UnknownSymbol => {
            session
                .declare("slot_extra", &[], bool_sort)
                .expect("a declaration");
        }
        _ => {}
    }
    let mut terms: Vec<Term> = Vec::with_capacity(table.query_len());
    let mut dropped = false;
    for id in 0..table.query_len() as u32 {
        let view = table.node(id);
        let mut arguments: Vec<Term> = table.args(id).iter().map(|&a| terms[a as usize]).collect();
        let operator = match view.operator {
            Operator::Apply(declaration) => {
                let declaration = match defect {
                    Defect::AliasedSymbol | Defect::DroppedSymbol if declaration == from => to,
                    _ => declaration,
                };
                Operator::Apply(declarations[&declaration])
            }
            Operator::And | Operator::Or
                if matches!(defect, Defect::DroppedArgument) && !dropped && arguments.len() > 2 =>
            {
                dropped = true;
                arguments.pop();
                view.operator
            }
            other => other,
        };
        terms.push(session.construct(operator, &arguments).expect("a term"));
    }
    for &root in table.assertion_nodes() {
        session
            .assert(terms[root as usize], None)
            .expect("an assertion");
    }
    if let Defect::Definition = defect {
        let mut reader = SExprReader::new("slot-definition.smt2");
        reader
            .feed(b"(define-fun slot_extra () Bool true)")
            .expect("a form");
        reader.finish();
        let ReadOutcome::Item(form) = reader.next_form().expect("a form") else {
            panic!("a definition");
        };
        define_fun(&mut session, form).expect("a definition");
    }
    let assumptions = match defect {
        Defect::Assumption => vec![session
            .apply(declarations[&booleans[0].1], &[])
            .expect("a Boolean")],
        _ => Vec::new(),
    };
    session
        .prepare_query(&assumptions, CheckLimits::default())
        .expect("a query")
}

#[test]
fn the_binding_refuses_each_defect_of_a_rebuilt_query() {
    let control = control();
    let input = source(UNSAT_STEP);
    let admitted = admit(
        &input.context,
        &input.signature,
        &input.assertions,
        &control,
    )
    .unwrap_or_else(|_| panic!("admitted"));
    let Ok(reduction) = reduce::reduce(&input, &admitted, &control) else {
        panic!("reduced");
    };
    let reason = |defect| match bind::check(
        &input,
        &admitted,
        &rebuilt(&reduction.snapshot, defect),
        reduction.cut.as_ref(),
        &control,
    ) {
        Ok(()) => "bound".to_owned(),
        Err(Refused::Internal(reason)) => reason,
        Err(Refused::Shape(refusal)) => refusal.label(),
        Err(Refused::Stopped(reason)) => format!("{reason:?}"),
    };
    let expected = [
        (Defect::None, "bound"),
        (
            Defect::Assumption,
            "slot binding: the query has assumptions",
        ),
        (
            Defect::UnknownSort,
            "slot binding: a sort the reduction does not declare",
        ),
        (
            Defect::FunctionWithArguments,
            "slot binding: a declaration with arguments",
        ),
        (
            Defect::UnknownSymbol,
            "slot binding: a symbol the reduction does not declare",
        ),
        (
            Defect::AliasedSymbol,
            "slot binding: one query node for two expected terms",
        ),
        (Defect::DroppedSymbol, "slot binding: a missing symbol"),
        (
            Defect::DroppedArgument,
            "slot binding: a node of another arity",
        ),
        (
            Defect::Definition,
            "slot binding: the query has definitions",
        ),
    ];
    // Three binding checks have no case here and stay as defence in depth:
    // "one name declared twice": `Session` refuses the second declaration first;
    // "a symbol of the wrong sort": every symbol is applied, so the node-sort check meets it too;
    // "a node of the wrong sort": `Session` types each application from its checked operator and
    // arguments, and a symbol node meets the symbol-sort check.
    for (defect, message) in expected {
        assert_eq!(reason(defect), message, "{defect:?}");
    }
}

/// Writes each listed script's admission, `admit` or its refusal, one `path\tverdict` line per
/// script; the list and the output are named by `AXIOM_SMT_SLOT_CENSUS_LIST` and
/// `AXIOM_SMT_SLOT_CENSUS_OUT`.
#[test]
#[ignore = "reads a script list named by the environment"]
fn census_of_listed_scripts() {
    let list = std::env::var("AXIOM_SMT_SLOT_CENSUS_LIST").unwrap();
    let out = std::env::var("AXIOM_SMT_SLOT_CENSUS_OUT").unwrap();
    let mut rows = String::new();
    for path in std::fs::read_to_string(list).unwrap().lines() {
        let text = std::fs::read_to_string(path).unwrap();
        let verdict = match bridge::source(&text) {
            Err(error) => format!("unread {error}"),
            Ok(input) => match admit(
                &input.context,
                &input.signature,
                &input.assertions,
                &control(),
            ) {
                Ok(admitted) => format!("admit {} {}", admitted.bound, admitted.steps),
                Err(Refused::Shape(refusal)) => refusal.label(),
                Err(Refused::Stopped(reason)) => format!("stopped {reason:?}"),
                Err(Refused::Internal(reason)) => format!("internal {reason}"),
            },
        };
        rows.push_str(&format!("{path}\t{verdict}\n"));
    }
    std::fs::write(out, rows).unwrap();
}
