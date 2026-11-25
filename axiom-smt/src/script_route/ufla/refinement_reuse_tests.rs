use super::super::{solve_reusing, Outcome};
use super::*;
use crate::query::CheckLimits;
use crate::reader::{FormReader, ReadOutcome};
use std::rc::Rc;

fn control() -> Rc<CheckControl> {
    Rc::new(CheckControl::new(&CheckLimits::default()))
}

fn script(source: &str) -> Script {
    let mut reader = FormReader::new("test");
    reader.feed(source.as_bytes()).unwrap();
    reader.finish();
    let mut forms = Vec::new();
    while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
        forms.push(form.to_sexpr());
    }
    super::super::super::term::ReadCache::with_boolean_arguments(false)
        .read(&[forms])
        .unwrap()
}

fn solve(cache: &mut Reuse, script: &mut Script) -> Outcome {
    solve_reusing(
        script,
        false,
        false,
        crate::certify::UnsatEvidenceLevel::Lemma,
        &control(),
        cache,
    )
}

const ROW: &str =
    "(declare-const a (Array Int Int))(declare-const x Int)(assert (= (select (store a 0 7) 0) x))";
const EXT: &str = "(declare-const a (Array Int Int))(declare-const b (Array Int Int))(declare-const i Int)(assert (= b (store a i (select a i))))(assert (not (= a b)))";

#[test]
fn parent_read_over_write_instances_survive_new_source_nodes_and_pop() {
    let mut cache = Reuse::new();
    let mut first = script(ROW);
    let Outcome::Sat(model) = solve(&mut cache, &mut first) else {
        panic!("a model")
    };
    assert_eq!(model.constants["x"], super::super::Value::Number(7.into()));
    assert!(cache
        .pending
        .as_ref()
        .unwrap()
        .records
        .iter()
        .any(|r| matches!(r, LemmaRecord::RowHit { .. })));
    cache.commit(first);
    for source in [
        format!("{ROW}(declare-const z Int)(assert (= z 4))"),
        ROW.to_owned(),
    ] {
        let mut next = script(&source);
        let seed = cache.seed(&mut next, &control()).unwrap().unwrap();
        assert!(seed
            .records
            .iter()
            .any(|r| matches!(r, LemmaRecord::RowHit { .. })));
        let mut terms = Terms {
            arena: &mut next.arena,
            functions: &next.functions,
        };
        assert!(kernel::admit(&mut terms, &seed.records, &seed.clauses).is_ok());
        let mut next = script(&source);
        let Outcome::Sat(model) = solve(&mut cache, &mut next) else {
            panic!("a model")
        };
        assert_eq!(model.constants["x"], super::super::Value::Number(7.into()));
        cache.commit(next);
    }
}

#[test]
fn cached_extensionality_and_witness_reads_are_rederived_after_source_growth() {
    let mut cache = Reuse::new();
    let mut first = script(EXT);
    let outcome = solve(&mut cache, &mut first);
    let mut cold_script = script(EXT);
    let cold = super::super::solve(
        &mut cold_script,
        false,
        false,
        crate::certify::UnsatEvidenceLevel::Lemma,
        &control(),
    );
    let describe = |outcome: &Outcome| match outcome {
        Outcome::Sat(_) => "sat".to_owned(),
        Outcome::Unsat(level) => format!("unsat {level:?}"),
        Outcome::Unknown(reason) => format!("unknown {reason}"),
    };
    assert!(
        matches!(
            &outcome,
            Outcome::Unsat(crate::certify::UnsatEvidenceLevel::Lemma)
        ),
        "reused {}; cold {}",
        describe(&outcome),
        describe(&cold)
    );
    let pending = cache.pending.as_ref().unwrap();
    assert!(pending
        .records
        .iter()
        .any(|r| matches!(r, LemmaRecord::Extensionality { .. })));
    let terms = Terms {
        arena: &mut first.arena,
        functions: &first.functions,
    };
    assert!(pending.records.iter().any(|r| match r {
        LemmaRecord::RowHit { read } | LemmaRecord::RowMiss { read } =>
            !kernel::LemmaTerms::witnesses_in(&terms, *read).is_empty(),
        _ => false,
    }));
    cache.commit(first);
    let source = format!("{EXT}(declare-const extra Int)(assert (= extra 3))");
    let mut next = script(&source);
    let seed = cache.seed(&mut next, &control()).unwrap().unwrap();
    let mut terms = Terms {
        arena: &mut next.arena,
        functions: &next.functions,
    };
    assert!(kernel::admit(&mut terms, &seed.records, &seed.clauses).is_ok());
    let mut next = script(&source);
    assert!(matches!(
        solve(&mut cache, &mut next),
        Outcome::Unsat(crate::certify::UnsatEvidenceLevel::Lemma)
    ));
}

#[test]
fn popped_source_reads_and_rebound_sorts_cannot_keep_old_refutations() {
    let mut cache = Reuse::new();
    let mut first = script(&format!("{ROW}(assert (= x 0))"));
    assert!(matches!(
        solve(&mut cache, &mut first),
        Outcome::Unsat(crate::certify::UnsatEvidenceLevel::Lemma)
    ));
    cache.commit(first);
    let mut parent = script("(declare-const a (Array Int Int))(declare-const x Int)");
    let len = parent.arena.len();
    assert!(cache.seed(&mut parent, &control()).unwrap().is_none());
    assert_eq!(parent.arena.len(), len);
    assert!(matches!(solve(&mut cache, &mut parent), Outcome::Sat(_)));
    let mut rebound = script("(declare-const a Int)(assert (= a 3))");
    let Outcome::Sat(model) = solve(&mut cache, &mut rebound) else {
        panic!("a model")
    };
    assert_eq!(model.constants["a"], super::super::Value::Number(3.into()));
}

#[test]
fn surviving_witnesses_are_renumbered_when_an_earlier_pair_is_popped() {
    let mut old = script("(declare-const a (Array Int Int))(declare-const b (Array Int Int))(declare-const z Int)(assert (= z 0))(assert (not (= a b)))(declare-const c (Array Int Int))");
    let source_nodes = old.arena.len();
    let a = old.arena.lookup(&Node::Var("a".into())).unwrap();
    let b = old.arena.lookup(&Node::Var("b".into())).unwrap();
    let c = old.arena.lookup(&Node::Var("c".into())).unwrap();
    let mut witnesses = kernel::Witnesses::default();
    assert_eq!(witnesses.lookup(a, b), None);
    let mut records = vec![
        LemmaRecord::Extensionality { left: a, right: c },
        LemmaRecord::Extensionality { left: a, right: b },
    ];
    let mut terms = Terms {
        arena: &mut old.arena,
        functions: &old.functions,
    };
    let mut discovery = Vec::new();
    for &record in &records {
        discovery.extend(kernel::derive(&mut terms, &mut witnesses, record).unwrap());
    }
    assert_eq!(witnesses.lookup(b, a), Some(1));
    let witness = kernel::LemmaTerms::witness(&mut terms, 1);
    let first = kernel::LemmaTerms::read(&mut terms, a, witness);
    let second = kernel::LemmaTerms::read(&mut terms, b, witness);
    records.push(LemmaRecord::ReadCongruence { first, second });
    discovery.extend(kernel::derive(&mut terms, &mut witnesses, records[2]).unwrap());
    let mut cache = Reuse::new();
    cache.finish(source_nodes, records, witnesses, discovery);
    cache.commit(old);
    let mut next = script("(declare-const a (Array Int Int))(declare-const b (Array Int Int))(declare-const z Int)(assert (= z 0))(assert (not (= a b)))(declare-const x Int)");
    let seed = cache.seed(&mut next, &control()).unwrap().unwrap();
    assert_eq!(seed.records.len(), 2);
    assert_eq!(seed.witnesses.lookup(a, b), Some(0));
    let mut terms = Terms {
        arena: &mut next.arena,
        functions: &next.functions,
    };
    assert!(kernel::admit(&mut terms, &seed.records, &seed.clauses).is_ok());
    let LemmaRecord::ReadCongruence { first, .. } = seed.records[1] else {
        panic!("a read")
    };
    assert_eq!(kernel::LemmaTerms::witnesses_in(&terms, first), vec![0]);
}

#[test]
fn invalid_cached_keys_and_generated_shapes_restore_the_cold_arena() {
    for which in 0..3 {
        let mut cache = Reuse::new();
        let mut first = script(ROW);
        assert!(matches!(solve(&mut cache, &mut first), Outcome::Sat(_)));
        cache.commit(first);
        let frozen = cache.frozen.as_mut().unwrap();
        let read = match which {
            0 => u32::MAX,
            1 => frozen.arena.app("select", vec![], Sort::Int),
            _ => {
                let array = frozen.arena.lookup(&Node::Var("a".into())).unwrap();
                let index = frozen.arena.lookup(&Node::Number(0.into())).unwrap();
                frozen.arena.app("select", vec![array, index], Sort::Bool)
            }
        };
        frozen.pending.records.push(LemmaRecord::RowHit { read });
        let mut next = script(ROW);
        let len = next.arena.len();
        assert!(cache.seed(&mut next, &control()).unwrap().is_none());
        assert_eq!(next.arena.len(), len);
        assert!(matches!(solve(&mut cache, &mut next), Outcome::Sat(_)));
    }
}

#[test]
fn a_stopped_seed_discards_retention_and_next_check_recovers() {
    let mut cache = Reuse::new();
    let mut first = script(ROW);
    assert!(matches!(solve(&mut cache, &mut first), Outcome::Sat(_)));
    cache.commit(first);
    let mut next = script(ROW);
    let len = next.arena.len();
    let stopped = CheckControl::new(&CheckLimits::default()).within_work(0);
    assert!(cache.seed(&mut next, &stopped).is_err());
    assert!(cache.frozen.is_none());
    assert_eq!(next.arena.len(), len);
    assert!(matches!(solve(&mut cache, &mut next), Outcome::Sat(_)));
}

#[test]
fn inactive_array_requests_do_not_enter_a_scalar_check() {
    let mut cache = Reuse::new();
    let mut first = script(EXT);
    assert!(matches!(
        solve(&mut cache, &mut first),
        Outcome::Unsat(crate::certify::UnsatEvidenceLevel::Lemma)
    ));
    assert!(cache
        .pending
        .as_ref()
        .unwrap()
        .records
        .iter()
        .any(|record| matches!(record, LemmaRecord::Extensionality { .. })));
    cache.commit(first);
    let mut scalar = script("(declare-const a (Array Int Int))(declare-const b (Array Int Int))(declare-const i Int)(declare-const x Int)(assert (= x 0))");
    let source_nodes = scalar.arena.len();
    assert!(cache.seed(&mut scalar, &control()).unwrap().is_none());
    assert_eq!(scalar.arena.len(), source_nodes);
    let Outcome::Sat(model) = solve(&mut cache, &mut scalar) else {
        panic!("a scalar model")
    };
    assert_eq!(model.constants["x"], super::super::Value::Number(0.into()));
}

#[test]
fn function_namespace_and_signature_changes_invalidate_theory_requests() {
    for (old, new) in [
        ("", "(declare-fun f (Int) Int)"),
        ("(declare-fun f (Int) Int)", "(declare-fun f (Int) Bool)"),
    ] {
        let mut cache = Reuse::new();
        let mut first = script(&format!("{ROW}{old}"));
        assert!(matches!(solve(&mut cache, &mut first), Outcome::Sat(_)));
        cache.commit(first);
        let mut next = script(&format!("{ROW}{new}"));
        assert!(cache.seed(&mut next, &control()).unwrap().is_none());
        assert!(matches!(solve(&mut cache, &mut next), Outcome::Sat(_)));
    }
}

#[test]
fn a_false_cached_discovery_hint_cannot_publish_a_refutation() {
    let mut cache = Reuse::new();
    let mut first = script(ROW);
    assert!(matches!(solve(&mut cache, &mut first), Outcome::Sat(_)));
    cache.commit(first);
    let frozen = cache.frozen.as_mut().unwrap();
    frozen.pending.discovery = vec![frozen.arena.intern(Node::Bool(false), Sort::Bool)];
    let mut next = script(ROW);
    let Outcome::Sat(model) = solve(&mut cache, &mut next) else {
        panic!("the cold search must recover a judged model")
    };
    assert_eq!(model.constants["x"], super::super::Value::Number(7.into()));
}

#[test]
fn stopped_checks_keep_completed_arithmetic_preparation_available() {
    fn minimum_work(warmed: Option<bool>) -> usize {
        let fits = |work| {
            let mut cache = Reuse::new();
            if let Some(commit) = warmed {
                let mut first = script(ROW);
                assert!(matches!(solve(&mut cache, &mut first), Outcome::Sat(_)));
                if commit {
                    cache.commit(first);
                }
                let mut stopped_script = script(ROW);
                let stopped = Rc::new(CheckControl::new(&CheckLimits::default()).within_work(0));
                assert!(matches!(
                    solve_reusing(
                        &mut stopped_script,
                        false,
                        false,
                        crate::certify::UnsatEvidenceLevel::Lemma,
                        &stopped,
                        &mut cache,
                    ),
                    Outcome::Unknown(_)
                ));
                assert!(cache.frozen.is_none());
            }
            let mut next = script(ROW);
            let bounded = Rc::new(CheckControl::new(&CheckLimits::default()).within_work(work));
            match solve_reusing(
                &mut next,
                false,
                false,
                crate::certify::UnsatEvidenceLevel::Lemma,
                &bounded,
                &mut cache,
            ) {
                Outcome::Sat(model) => {
                    assert_eq!(model.constants["x"], super::super::Value::Number(7.into()));
                    true
                }
                Outcome::Unknown(_) => false,
                Outcome::Unsat(_) => panic!("a satisfiable read-over-write"),
            }
        };
        let (mut lower, mut upper) = (0, 1);
        while !fits(upper) {
            lower = upper;
            upper *= 2;
            assert!(upper <= 65536);
        }
        while lower + 1 < upper {
            let middle = lower + (upper - lower) / 2;
            if fits(middle) {
                upper = middle;
            } else {
                lower = middle;
            }
        }
        upper
    }
    let cold = minimum_work(None);
    for committed in [false, true] {
        let retained = minimum_work(Some(committed));
        assert!(retained < cold, "retained {retained}, cold {cold}");
    }
}
