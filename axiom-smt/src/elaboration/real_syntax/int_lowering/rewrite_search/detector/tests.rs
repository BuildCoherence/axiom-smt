use super::*;
use crate::elaboration::real_syntax::int_lowering::{pipe, refinement, Meter, Refusal};
use crate::elaboration::real_syntax::RealSyntaxLogic;
use crate::query::{CancellationToken, CheckLimits};

fn fixture(body: &str, _enabled: bool) -> (Originals, usize) {
    let source = super::super::super::tests::script(body);
    let control = CheckControl::new(&CheckLimits::default());
    let mut meter = Meter {
        control: &control,
        used: 0,
        bound: usize::MAX,
        bits: 1_048_576,
    };
    let prepared = pipe::prepare(
        &mut source.as_bytes(),
        "detector",
        RealSyntaxLogic::QfLia,
        &mut meter,
    )
    .unwrap();
    (prepared.originals, meter.used)
}

fn check(body: &str, expected: bool) {
    let (original, _) = fixture(body, true);
    let control = CheckControl::new(&CheckLimits::default());
    let candidates = super::candidates(&original, &control).unwrap();
    assert_eq!(
        eligible(&original, &candidates, &control).unwrap(),
        expected
    );
}

#[test]
fn finite_detector_covers_constant_trees_closed_arithmetic_and_literal_guards() {
    for body in [
        "(assert (= (ite b 1 2) 1))",
        "(assert (= (ite b (+ 1 2) (* 2 3)) (- 7 4)))",
        "(assert (= (ite b 1 2) (ite c 2 3)))",
        "(assert (= (ite true 1 x) 1))",
        "(assert (= (ite false x 2) 2))",
        "(assert (= (ite b 2 2) 2))",
    ] {
        check(body, true);
    }
}

#[test]
fn finite_detector_rejects_unrelated_and_nonfinite_integer_ites() {
    for body in [
        "(assert (= (+ x (ite b 1 2)) 4))",
        "(assert (< (ite b 1 2) 3))",
        "(assert (= (ite b x 2) 3))",
        "(assert (= (ite b (+ x 1) 2) 3))",
        "(assert (= x (+ 1 2)))",
    ] {
        check(body, false);
    }
}

#[test]
fn finite_detector_nary_equality_accepts_any_eligible_first_operand_pair() {
    check("(assert (= 1 x (ite b 1 2)))", true);
    check("(assert (= (ite b 1 2) x 1))", true);
    check("(assert (= x (ite b 1 2) 1))", false);
}

#[test]
fn finite_detector_keeps_definition_arguments_distinct() {
    check(
        "(define-fun f ((p Int)) Int (ite b p 2))(assert (= (f 1) 1))(assert (= (f x) 3))",
        true,
    );
    check(
        "(define-fun f ((p Int)) Int (ite b p 2))(assert (= (f x) 3))",
        false,
    );
    check(
        "(define-fun f ((p Int)) Int (ite b p 2))(assert (= (f 1) 1))(assert (= (f 3) 3))",
        true,
    );
    let (original, _) = fixture(
        "(define-fun f ((p Int)) Int (ite b p 2))(assert (= (f 1) 1))(assert (= (f x) 3))",
        true,
    );
    let first = original.nodes[offset(original.roots[0].node).unwrap()].args[0];
    let second = original.nodes[offset(original.roots[1].node).unwrap()].args[0];
    let control = CheckControl::new(&CheckLimits::default());
    let mut detector = Detector {
        original: &original,
        control: &control,
        entries: None,
        tasks: Vec::new(),
    };
    assert!(detector.classify(first).unwrap() == Shape::FiniteTree);
    assert!(detector.classify(second).unwrap() == Shape::Other);
}

#[test]
fn candidate_collection_keeps_synthesized_divisibility_out_of_the_ledger() {
    let (original, _) = fixture(
        "(assert ((_ divisible 2) (ite b 2 4)))(assert (= (ite b 1 2) 1))",
        true,
    );
    let control = CheckControl::new(&CheckLimits::default());
    let candidates = super::candidates(&original, &control).unwrap();
    assert_eq!(candidates, vec![original.roots[1].node]);
}

#[test]
fn finite_detector_shares_memo_entries_and_ignores_unrelated_nodes() {
    let (mut original, _) = fixture("(assert (= (ite b (+ 1 2) (ite c x 3)) 3))", true);
    let control = CheckControl::new(&CheckLimits::default());
    let candidates = super::candidates(&original, &control).unwrap();
    let before = original.nodes.len();
    for _ in 0..1000 {
        original.nodes.push(RealNode {
            kind: K::BoolLiteral(true),
            sort: RealSort::Boolean,
            args: Box::new([]),
            constant: None,
        });
    }
    let mut detector = Detector {
        original: &original,
        control: &control,
        entries: None,
        tasks: Vec::new(),
    };
    assert!(!detector.eligible(&candidates).unwrap());
    let visited = detector.entries.as_ref().map_or(0, HashMap::len);
    assert!(visited > 0);
    assert!(visited < before);
    assert!(!detector.eligible(&candidates).unwrap());
    assert_eq!(detector.entries.as_ref().map_or(0, HashMap::len), visited);
}

#[test]
fn terminal_shapes_and_immediate_nonfinite_branches_need_no_work_arena() {
    for (body, expected) in [
        ("(assert (= (ite b x 2) 3))", false),
        ("(assert (= 3 (ite b 2 x)))", false),
        ("(assert (= x (ite b 1 2)))", false),
        ("(assert (= (ite b 1 2) 1))", true),
        ("(assert (= (ite true 1 x) 1))", true),
    ] {
        let (original, _) = fixture(body, true);
        let candidates = [original.roots[0].node];
        let control = CheckControl::new(&CheckLimits::default());
        let mut detector = Detector {
            original: &original,
            control: &control,
            entries: None,
            tasks: Vec::new(),
        };
        assert_eq!(detector.eligible(&candidates).unwrap(), expected);
        assert!(detector.entries.is_none());
        assert_eq!(detector.tasks.capacity(), 0);
    }
}

#[test]
fn shallow_negative_equalities_never_allocate_candidate_storage() {
    for body in [
        "(assert (= (ite b x 2) 3))",
        "(assert (= 3 (ite b 2 x)))",
        "(assert (= x (ite b 1 2)))",
        "(assert (= (ite true x 2) 3))",
        "(assert (= (ite false 2 x) 3))",
    ] {
        let (original, _) = fixture(body, true);
        let candidates =
            super::candidates(&original, &CheckControl::new(&CheckLimits::default())).unwrap();
        assert!(candidates.is_empty());
        assert_eq!(candidates.capacity(), 0);
    }
}

#[test]
fn shallow_hint_keeps_finite_and_unknown_composite_pairs() {
    for (body, expected) in [
        ("(assert (= (ite b 1 2) 1))", true),
        ("(assert (= 1 x (ite b 1 2)))", true),
        ("(assert (= (ite b 1 2) x 1))", true),
        ("(assert (= (ite true 1 x) 1))", true),
        ("(assert (= (ite b (+ 1 2) 4) 3))", true),
        ("(assert (= (ite b (+ x 1) 4) 3))", false),
    ] {
        let (original, _) = fixture(body, true);
        let candidates =
            super::candidates(&original, &CheckControl::new(&CheckLimits::default())).unwrap();
        assert!(!candidates.is_empty());
        let control = CheckControl::new(&CheckLimits::default());
        assert_eq!(
            eligible(&original, &candidates, &control).unwrap(),
            expected
        );
    }
}

#[test]
fn shallow_hint_rejects_malformed_term_metadata() {
    let (mut original, _) = fixture("(assert (= (ite b 1 2) 1))", true);
    let args = original.nodes[offset(original.roots[0].node).unwrap()]
        .args
        .clone();
    let control = CheckControl::new(&CheckLimits::default());
    assert!(may_rewrite_equality(&original, &[u32::MAX, args[1]], &control).is_err());
    let tree = offset(args[0]).unwrap();
    original.nodes[tree].args[2] = u32::MAX;
    assert!(may_rewrite_equality(&original, &args, &control).is_err());
    assert!(super::candidates(&original, &control).is_err());
    original.nodes[tree].args = Box::new([]);
    assert!(!may_rewrite_equality(&original, &args, &control).unwrap());
}

#[test]
fn finite_detector_stop_and_bad_metadata_discard_the_attempt() {
    let (original, _) = fixture("(assert (= (ite b 1 2) 1))", true);
    let candidates =
        super::candidates(&original, &CheckControl::new(&CheckLimits::default())).unwrap();
    let token = CancellationToken::new();
    token.cancel();
    let stopped = CheckControl::new(&CheckLimits {
        cancellation: Some(token),
        ..CheckLimits::default()
    });
    assert!(matches!(
        super::candidates(&original, &stopped),
        Err(Failure::Stopped(StopReason::Cancelled))
    ));
    assert!(matches!(
        eligible(&original, &candidates, &stopped),
        Err(Failure::Stopped(StopReason::Cancelled))
    ));
    let control = CheckControl::new(&CheckLimits::default());
    assert!(eligible(&original, &[u32::MAX], &control).is_err());
    assert!(eligible(&original, &candidates, &control).unwrap());
}

#[test]
fn refinement_preparation_retains_original_ites_and_obeys_stop() {
    let source = super::super::super::tests::script("(assert (= (ite b 1 2) 1))");
    let control = CheckControl::new(&CheckLimits::default());
    let mut meter = Meter {
        control: &control,
        used: 0,
        bound: usize::MAX,
        bits: 1_048_576,
    };
    let prepared =
        refinement::prepare(source.as_bytes(), RealSyntaxLogic::QfLia, &[], &mut meter).unwrap();
    assert!(prepared
        .originals
        .nodes
        .iter()
        .any(|node| node.kind == K::Itte));
    assert_eq!(prepared.originals.roots.len(), 1);
    let token = CancellationToken::new();
    token.cancel();
    let stopped = CheckControl::new(&CheckLimits {
        cancellation: Some(token),
        ..CheckLimits::default()
    });
    let mut meter = Meter {
        control: &stopped,
        used: 0,
        bound: usize::MAX,
        bits: 1_048_576,
    };
    assert!(matches!(
        refinement::prepare(source.as_bytes(), RealSyntaxLogic::QfLia, &[], &mut meter),
        Err(Failure::Refused(Refusal::Unbound(reason)))
            if reason == "refinement read: Stopped(Cancelled)"
    ));
    assert_eq!(meter.used, 0);
    assert_eq!(stopped.poll(), Err(StopReason::Cancelled));
}
