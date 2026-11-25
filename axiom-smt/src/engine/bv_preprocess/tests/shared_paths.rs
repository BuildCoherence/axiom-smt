use super::*;
use crate::certify::bv_roots;
use crate::engine::bv_preprocess::{checked_roots::View, passes};
use std::collections::HashSet;

fn with_expanded<R>(expanded: bool, run: impl FnOnce() -> R) -> R {
    struct Restore(bool);
    impl Drop for Restore {
        fn drop(&mut self) {
            passes::EXPANDED_PATHS.with(|flag| flag.set(self.0));
        }
    }
    let _restore = Restore(passes::EXPANDED_PATHS.with(|flag| flag.replace(expanded)));
    run()
}

fn chain(count: usize) -> BvProblem {
    let mut fx = Fx::new(&[("x", W)]);
    let x = fx.var("x");
    let one = fx.const_(1);
    let leaf = fx.equal(x, one);
    let mut root = leaf;
    for _ in 1..count {
        root = fx.and(root, leaf);
    }
    fx.finish(&[root])
}

fn normalized(original: &BvProblem, expanded: bool) -> (BvProblem, Vec<bv_roots::Step<IrId>>) {
    let (roots, records) = with_expanded(expanded, || {
        passes::normalize(original, &control(), usize::MAX).unwrap()
    });
    let target = original.with_roots(roots, &control()).unwrap();
    (target, records)
}

fn minimum_work(
    original: &BvProblem,
    target: &BvProblem,
    records: &[bv_roots::Step<IrId>],
) -> usize {
    let mut low = 0;
    let mut high = 100_000;
    while low < high {
        let middle = (low + high) / 2;
        if bv_roots::check(View(original), View(target), records, &control(), middle).is_ok() {
            high = middle;
        } else {
            low = middle + 1;
        }
    }
    low
}

#[test]
fn shared_paths_preserve_expanded_records_targets_and_work_boundaries() {
    for count in [2, 17, 513] {
        let original = chain(count);
        let (target, shared) = normalized(&original, false);
        let (old_target, expanded) = normalized(&original, true);
        assert_eq!(target.roots(), old_target.roots());
        assert_eq!(shared, expanded);
        for records in [&shared, &expanded] {
            bv_roots::check(
                View(&original),
                View(&target),
                records,
                &control(),
                usize::MAX,
            )
            .unwrap()
            .bind(View(&original), View(&target), &control(), usize::MAX)
            .unwrap();
        }
        if count < 20 {
            assert_eq!(
                minimum_work(&original, &target, &shared),
                minimum_work(&original, &target, &expanded)
            );
        }
    }
}

#[test]
fn shared_paths_keep_distinct_paths_to_the_same_leaf() {
    let original = chain(9);
    let (target, mut records) = normalized(&original, false);
    assert_eq!(records[0].leaf, records[1].leaf);
    records[0].path = records[1].path.clone();
    assert!(matches!(
        bv_roots::check(
            View(&original),
            View(&target),
            &records,
            &control(),
            usize::MAX
        ),
        Err(bv_roots::Error::InvalidRecord)
    ));
}

#[test]
fn shared_path_storage_grows_with_the_tree() {
    let count = 513;
    let original = chain(count);
    let (_, records) = normalized(&original, false);
    let mut seen = HashSet::new();
    let bytes: usize = records
        .iter()
        .map(|step| step.path.storage())
        .filter_map(|(address, bytes)| seen.insert(address).then_some(bytes))
        .sum();
    assert!(bytes <= count * 128, "{bytes} bytes for {count} leaves");
}

#[test]
fn shared_paths_preserve_a_published_sat_answer() {
    let mut fx = Fx::new(&[("x", W)]);
    let x = fx.var("x");
    let one = fx.const_(1);
    let three = fx.const_(3);
    let p = fx.equal(x, one);
    let q = fx.ult(x, three);
    let root = fx.and(p, q);
    let original = fx.finish(&[root]);
    assert!(matches!(
        decide_preprocessed(&original, &budget(), &control()).unwrap(),
        BvOutcome::Satisfiable(_)
    ));
}

#[test]
#[ignore]
fn shared_path_setup_profile() {
    let count = std::env::var("BV_PATH_LEAVES").unwrap().parse().unwrap();
    let expanded = match std::env::var("BV_PATH_ARM").unwrap().as_str() {
        "expanded" => true,
        "shared" => false,
        _ => panic!("unknown path representation"),
    };
    let original = chain(count);
    with_expanded(expanded, || {
        for _ in 0..2 {
            let (target, records) = normalized(&original, expanded);
            bv_roots::check(
                View(&original),
                View(&target),
                &records,
                &control(),
                usize::MAX,
            )
            .unwrap()
            .bind(View(&original), View(&target), &control(), usize::MAX)
            .unwrap();
            std::hint::black_box((target, records));
        }
    });
}

fn file_fixture(original: &BvProblem, mode: &str) {
    if mode == "differential" {
        let (target, shared) = normalized(original, false);
        let (expanded_target, expanded) = normalized(original, true);
        assert_eq!(target.roots(), expanded_target.roots());
        assert_eq!(shared, expanded);
        for records in [&shared, &expanded] {
            bv_roots::check(
                View(original),
                View(&target),
                records,
                &control(),
                usize::MAX,
            )
            .unwrap()
            .bind(View(original), View(&target), &control(), usize::MAX)
            .unwrap();
        }
        return;
    }
    let expanded = match mode {
        "expanded" => true,
        "shared" => false,
        _ => panic!("unknown path representation"),
    };
    with_expanded(expanded, || {
        for _ in 0..2 {
            let (target, records) = normalized(original, expanded);
            bv_roots::check(
                View(original),
                View(&target),
                &records,
                &control(),
                usize::MAX,
            )
            .unwrap()
            .bind(View(original), View(&target), &control(), usize::MAX)
            .unwrap();
            std::hint::black_box((target, records));
        }
    });
}

#[test]
fn malformed_shared_paths_and_records_cannot_authorize_a_target() {
    let mut fx = Fx::new(&[("x", W)]);
    let x = fx.var("x");
    let one = fx.const_(1);
    let p = fx.equal(x, one);
    let truth = fx.bconst(true);
    let root = fx.and(truth, p);
    let original = fx.finish(&[root]);
    let (target, records) = normalized(&original, false);
    for mutation in 0..9 {
        let mut changed = records.clone();
        match mutation {
            0 => changed[0].original.ordinal += 1,
            1 => changed[0].leaf = p,
            2 => changed[0].rule = bv_roots::Rule::OriginalRoot,
            3 => changed[0].action = bv_roots::Action::Keep,
            _ => {
                let mut builder = bv_roots::PathBuilder::default();
                let tail = match mutation {
                    4 => None,
                    5 => Some(builder.push(None, u32::MAX)),
                    6 => Some(builder.push(None, 1)),
                    7 => {
                        let parent = builder.push(None, 0);
                        Some(builder.push(Some(parent), 0))
                    }
                    8 => Some(usize::MAX),
                    _ => unreachable!(),
                };
                changed[0].path = builder.finish().path(tail);
            }
        }
        assert!(
            matches!(
                bv_roots::check(
                    View(&original),
                    View(&target),
                    &changed,
                    &control(),
                    usize::MAX
                ),
                Err(bv_roots::Error::InvalidRecord)
            ),
            "mutation {mutation}"
        );
    }
}

#[test]
fn shared_producer_preserves_each_work_boundary() {
    for count in [2, 9] {
        let original = chain(count);
        for limit in 0..512 {
            let run = |expanded| {
                with_expanded(expanded, || passes::normalize(&original, &control(), limit))
            };
            assert_eq!(run(false), run(true), "leaves {count}, limit {limit}");
        }
    }
}

fn captured_problem(source: &str) -> BvProblem {
    use crate::command::{execute, CommandOutcomeKind, CommandRequest};
    use crate::query::{Logic, ProofMode, SessionConfig};
    use crate::reader::{ReadOutcome, SExprReader};
    use crate::session::Session;

    let mut session = Session::try_with_config(SessionConfig {
        logic: Logic::QfBv,
        proof_mode: ProofMode::Disabled,
    })
    .unwrap();
    let mut reader = SExprReader::new("root-paths.smt2");
    reader.feed(source.as_bytes()).unwrap();
    reader.finish();
    while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
        let command = execute(&mut session, form, CheckLimits::default()).unwrap();
        if let CommandOutcomeKind::Request(CommandRequest::Check(prepared)) = command.kind {
            return crate::engine::bv_query::lower(
                prepared.snapshot().unwrap(),
                prepared.control().unwrap(),
            )
            .unwrap()
            .problem;
        }
    }
    panic!("the fixture requires a check command");
}

#[test]
fn file_capture_keeps_production_binary_conjunctions() {
    let problem = captured_problem("(set-logic QF_BV)(declare-const p Bool)(declare-const q Bool)(declare-const r Bool)(assert (and p q r))(check-sat)");
    let conjunctions: Vec<_> = problem
        .nodes()
        .iter()
        .filter(|node| node.kind == crate::engine::ir::IrKind::Ground(crate::term::Operator::And))
        .collect();
    assert_eq!(conjunctions.len(), 2);
    assert!(conjunctions.iter().all(|node| node.arguments.len() == 2));
}

#[test]
#[ignore]
fn root_path_file_fixture() {
    let source = std::fs::read_to_string(std::env::var("BV_PATH_FILE").unwrap()).unwrap();
    let mode = std::env::var("BV_PATH_MODE").unwrap();
    file_fixture(&captured_problem(&source), &mode);
}
